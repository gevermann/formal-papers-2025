module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, Shireen K. Manchingal,
   Fabio Cuzzolin, "Credal and Interval Deep Evidential Classifications", arXiv:2512.05526 (v1),
   https://arxiv.org/abs/2512.05526. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2512_05526.DirichletCategorical

import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Credal Sets, Finitely Generated Credal Sets, and Normalizing-Flow Predictive Credal Sets

This module formalizes Section 3.1 of Caprio, Manchingal, and Cuzzolin,
*Credal and Interval Deep Evidential Classifications* (`arXiv:2512.05526v1`), using
Mathlib's `convexHull`/`extremePoints`/Krein–Milman theorems and `TauCeti`'s
`categoricalMeasure` and `dirichletMeasure`.

## Main declarations

* `Papers.arxiv_2512_05526.eventFun`, `Papers.arxiv_2512_05526.measureToFun`,
  `Papers.arxiv_2512_05526.funToSimplex`, `Papers.arxiv_2512_05526.funToMeasure`: event
  probability map `A ↦ P.real A`, finite-space embedding and inverse between probability measures
  (`Measure Y`), `StdSimplex ℝ≥0 Y`, and `Y → ℝ`, plus weak-topology closedness equivalence on
  `MeasureTheory.ProbabilityMeasure Y`.
* `Papers.arxiv_2512_05526.IsCredalSet`, `Papers.arxiv_2512_05526.extremeMeasures`,
  `Papers.arxiv_2512_05526.IsFGCS`, `Papers.arxiv_2512_05526.isCredalSet_iff_measureToFun`,
  `Papers.arxiv_2512_05526.mem_extremeMeasures_iff_measureToFun`: credal sets (closed convex sets
  of probability measures), extreme points, finitely generated credal sets (FGCSs), and finite-space
  PMF-vector equivalences.
* `Papers.arxiv_2512_05526.credalHull`,
  `Papers.arxiv_2512_05526.mem_credalHull_iff_measureToFun`,
  `Papers.arxiv_2512_05526.likelihoodFun`, `Papers.arxiv_2512_05526.likelihoodCredalSet`,
  `Papers.arxiv_2512_05526.predictiveCredalSet`:
  convex hulls of probability measures, Krein–Milman representation
  `𝓟 = credalHull (extremeMeasures 𝓟)` for FGCSs, normalizing-flow likelihood FGCS, and
  `posteriorPredictive_mem_predictiveCredalSet_of_mem_likelihoodCredalSet`,
  `exists_mem_likelihoodCredalSet_posteriorPredictive_eq`, and
  `mem_predictiveCredalSet_iff_exists_mem_likelihoodCredalSet` showing exact equivalence
  between likelihood mixtures in `likelihoodCredalSet` and
  `predictiveCredalSet = Conv({Cat(π'_s)}_{s=1}^S)`.

## Source correspondence

* `aoas-sample.tex` (`arXiv:2512.05526v1`), Remark 1:
  `simplexHomeomorphProbabilityMeasure`.
* `aoas-sample.tex` (`arXiv:2512.05526v1`), Section 3.1: `IsCredalSet`,
  `isCredalSet_iff_isClosed_preimage`,
  `extremeMeasures`, `mem_extremeMeasures_iff_not_convexComb`, `IsFGCS`, `credalHull`,
  `likelihoodFun`, `likelihoodCredalSet`, `predictiveCredalSet`, `predictiveCredalSet_isFGCS`,
  `extremeMeasures_predictiveCredalSet_subset`,
  `posteriorPredictive_mem_predictiveCredalSet_of_mem_likelihoodCredalSet`,
  `exists_mem_likelihoodCredalSet_posteriorPredictive_eq`,
  `mem_predictiveCredalSet_iff_exists_mem_likelihoodCredalSet`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2512_05526

section ProbabilityVectorBridge

variable {Y : Type*}

/-- Event probability function `A ↦ P.real A` associated with a measure `P` on `Y`. -/
def eventFun [MeasurableSpace Y] (P : Measure Y) (A : Set Y) : ℝ := P.real A

/-- Definitional unfolding of `eventFun`. -/
lemma eventFun_def [MeasurableSpace Y] (P : Measure Y) :
    eventFun P = fun A ↦ P.real A := by rfl

/-- Pointwise evaluation of `eventFun`. -/
@[simp, grind =] lemma eventFun_apply [MeasurableSpace Y] (P : Measure Y) (A : Set Y) :
    eventFun P A = P.real A := by rfl

/-- Any finite measures agreeing on `eventFun` are equal. -/
theorem eventFun_inj_of_isFiniteMeasure [MeasurableSpace Y]
    {P Q : Measure Y} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : eventFun P = eventFun Q) : P = Q := by
  refine Measure.ext fun A _ ↦ ?_
  have hA := congrFun h A
  rw [eventFun_apply, eventFun_apply] at hA
  rw [← ofReal_measureReal (measure_ne_top P A), ← ofReal_measureReal (measure_ne_top Q A), hA]

/-- Probability mass vector `j ↦ P.real {j}` associated with a measure `P` on `Y`. -/
def measureToFun [MeasurableSpace Y] (P : Measure Y) (j : Y) : ℝ := P.real {j}

/-- Definitional unfolding of `measureToFun`. -/
lemma measureToFun_def [MeasurableSpace Y] (P : Measure Y) :
    measureToFun P = fun j ↦ P.real {j} := by rfl

/-- Pointwise evaluation of `measureToFun`. -/
@[simp, grind =] lemma measureToFun_apply [MeasurableSpace Y] (P : Measure Y) (j : Y) :
    measureToFun P j = P.real {j} := by rfl

/-- Every coordinate of `measureToFun P` is nonnegative. -/
lemma measureToFun_nonneg [MeasurableSpace Y] (P : Measure Y) (j : Y) :
    0 ≤ measureToFun P j :=
  measureReal_nonneg

/-- For a probability measure on a finite measurable singleton space, `measureToFun P` sums to
`1`. -/
lemma measureToFun_sum_eq_one [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure Y) [IsProbabilityMeasure P] : ∑ j, measureToFun P j = 1 := by
  simp [measureToFun_apply]

/-- Total probability `P.real A` as a finite sum over `A` when `Y` has measurable singletons. -/
lemma measureReal_eq_sum_measureToFun [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure Y) [IsFiniteMeasure P] (A : Finset Y) :
    P.real (A : Set Y) = ∑ j ∈ A, measureToFun P j := by
  simp [measureToFun_apply]

/-- Any finite measures on a finite measurable singleton space agreeing on `measureToFun` are
equal. -/
theorem measureToFun_inj_of_isFiniteMeasure [Finite Y] [MeasurableSpace Y]
    {P Q : Measure Y} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : measureToFun P = measureToFun Q) : P = Q := by
  refine Measure.ext_of_singleton fun j ↦ ?_
  have hj := congrFun h j
  rw [measureToFun_apply, measureToFun_apply] at hj
  rw [← ofReal_measureReal (measure_ne_top P _), ← ofReal_measureReal (measure_ne_top Q _), hj]

/-- For `p : StdSimplex ℝ≥0 Y`, `measureToFun (categoricalMeasure p) j = p.weights j`. -/
lemma measureToFun_categoricalMeasure [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (p : StdSimplex ℝ≥0 Y) (j : Y) :
    measureToFun (categoricalMeasure p) j = p.weights j :=
  categoricalMeasure_real_singleton p j

/-- Convert a nonnegative real probability vector summing to `1` into `StdSimplex ℝ≥0 Y`. -/
def funToSimplex [Fintype Y] (p : Y → ℝ) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) :
    StdSimplex ℝ≥0 Y where
  weights := Finsupp.equivFunOnFinite.symm fun j ↦ NNReal.mk (p j) (hp0 j)
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    apply NNReal.coe_injective
    rw [NNReal.coe_sum, NNReal.coe_one]
    simpa [NNReal.coe_mk] using hp1

/-- Weight coordinate of `funToSimplex`. -/
@[simp] lemma funToSimplex_weights [Fintype Y] (p : Y → ℝ) (hp0 : ∀ j, 0 ≤ p j)
    (hp1 : ∑ j, p j = 1) (j : Y) : ((funToSimplex p hp0 hp1).weights j : ℝ) = p j := by rfl

/-- Measure `∑ j, ENNReal.ofReal (p j) • Measure.dirac j` induced by weights `p : Y → ℝ`. -/
def funToMeasure [Fintype Y] [MeasurableSpace Y] (p : Y → ℝ) : Measure Y :=
  ∑ j, ENNReal.ofReal (p j) • Measure.dirac j

/-- Definitional unfolding of `funToMeasure`. -/
lemma funToMeasure_def [Fintype Y] [MeasurableSpace Y] (p : Y → ℝ) :
    funToMeasure p = ∑ j, ENNReal.ofReal (p j) • Measure.dirac j := by rfl

/-- Singleton measure of `funToMeasure p` at `{j}`. -/
@[simp] lemma funToMeasure_singleton [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : Y → ℝ) (j : Y) : funToMeasure p {j} = ENNReal.ofReal (p j) := by
  classical
  rw [funToMeasure_def, _root_.sum_apply]
  simp [Pi.single_apply]

/-- When `p ≥ 0` and `∑ j, p j = 1`, `funToMeasure p` equals `categoricalMeasure` of
`funToSimplex`. -/
lemma funToMeasure_eq_categoricalMeasure [Fintype Y] [MeasurableSpace Y] (p : Y → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) :
    funToMeasure p = categoricalMeasure (funToSimplex p hp0 hp1) := by
  rw [funToMeasure_def, categoricalMeasure_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [funToSimplex]
  simp [ENNReal.ofReal_eq_coe_nnreal (hp0 j)]

/-- When `p ≥ 0` and `∑ j, p j = 1`, `funToMeasure p` is a probability measure. -/
lemma isProbabilityMeasure_funToMeasure [Fintype Y] [MeasurableSpace Y] {p : Y → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) : IsProbabilityMeasure (funToMeasure p) := by
  rw [funToMeasure_eq_categoricalMeasure p hp0 hp1]; infer_instance

/-- When `p ≥ 0`, `measureToFun (funToMeasure p) = p`. -/
@[simp] lemma measureToFun_funToMeasure [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {p : Y → ℝ} (hp0 : ∀ j, 0 ≤ p j) :
    measureToFun (funToMeasure p) = p := by
  ext j
  rw [measureToFun_apply, measureReal_def, funToMeasure_singleton, ENNReal.toReal_ofReal (hp0 j)]

/-- `funToMeasure (measureToFun P) = P` for every probability measure `P`. -/
@[simp] lemma funToMeasure_measureToFun [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P : Measure Y) [IsProbabilityMeasure P] :
    funToMeasure (measureToFun P) = P := by
  have _ : IsProbabilityMeasure (funToMeasure (measureToFun P)) :=
    isProbabilityMeasure_funToMeasure (measureToFun_nonneg P) (measureToFun_sum_eq_one P)
  exact measureToFun_inj_of_isFiniteMeasure (measureToFun_funToMeasure (measureToFun_nonneg P))

/-- The simplex polytope in `Y → ℝ`. -/
def simplexSet (Y : Type*) [Fintype Y] : Set (Y → ℝ) :=
  { p : Y → ℝ | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 }

/-- Definitional unfolding of `simplexSet`. -/
lemma simplexSet_def (Y : Type*) [Fintype Y] :
    simplexSet Y = { p : Y → ℝ | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 } := by rfl

/-- Membership characterization for `simplexSet`. -/
lemma mem_simplexSet_iff [Fintype Y] {p : Y → ℝ} :
    p ∈ simplexSet Y ↔ (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 := by rfl

/-- `simplexSet Y` is convex. -/
lemma convex_simplexSet (Y : Type*) [Fintype Y] : Convex ℝ (simplexSet Y) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hp.1 j)) (mul_nonneg hb (hq.1 j)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.2, hq.2, mul_one, hab]

/-- `simplexSet Y` is closed in `Y → ℝ`. -/
lemma isClosed_simplexSet (Y : Type*) [Fintype Y] : IsClosed (simplexSet Y) := by
  have heq : simplexSet Y = (⋂ j : Y, { p : Y → ℝ | 0 ≤ p j }) ∩ { p : Y → ℝ | ∑ j, p j = 1 } :=
    by ext p; simp [simplexSet_def]
  have hsum_cont : Continuous (fun p : Y → ℝ ↦ ∑ j, p j) := by fun_prop
  rw [heq]
  exact (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_eq hsum_cont continuous_const)

/-- `simplexSet Y` is compact in `Y → ℝ`. -/
lemma isCompact_simplexSet (Y : Type*) [Fintype Y] : IsCompact (simplexSet Y) := by
  have hsub : simplexSet Y ⊆ Set.univ.pi fun _ : Y ↦ Set.Icc (0 : ℝ) 1 := by
    intro p hp j _
    exact ⟨hp.1 j, hp.2 ▸ Finset.single_le_sum (fun l _ ↦ hp.1 l) (Finset.mem_univ j)⟩
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset (isClosed_simplexSet Y) hsub

/-- Image of probability measures under `measureToFun` is `simplexSet Y`. -/
lemma measureToFun_mem_simplexSet [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure Y) [IsProbabilityMeasure P] : measureToFun P ∈ simplexSet Y :=
  ⟨measureToFun_nonneg P, measureToFun_sum_eq_one P⟩

/-- Weak-convergence topology on `ProbabilityMeasure Y` (for finite discrete `Y`) agrees with the
Euclidean product topology via `measureToFun`: a set `𝓟` of probability measures has closed preimage
in `ProbabilityMeasure Y` iff `measureToFun '' 𝓟` is closed in `Y → ℝ`. -/
theorem isClosed_preimage_probabilityMeasure_iff [Finite Y] [MeasurableSpace Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [OpensMeasurableSpace Y]
    [MeasurableSingletonClass Y] {𝓟 : Set (Measure Y)}
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) :
    IsClosed (ProbabilityMeasure.toMeasure ⁻¹' 𝓟) ↔ IsClosed (measureToFun '' 𝓟) := by
  let _ := Fintype.ofFinite Y
  let f : ProbabilityMeasure Y → (Y → ℝ) := fun μ ↦ measureToFun (μ : Measure Y)
  let g : ProbabilityMeasure Y → StdSimplex ℝ≥0 Y :=
    fun μ ↦ funToSimplex (f μ) (measureToFun_nonneg _) (measureToFun_sum_eq_one _)
  let h : StdSimplex ℝ≥0 Y → ProbabilityMeasure Y :=
    fun p ↦ (categoricalMeasure p).toProbabilityMeasure
  have hf_cont : Continuous f := by
    rw [continuous_pi_iff]
    intro j
    let φ : Y →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨Set.indicator ({j} : Set Y) 1, continuous_of_discreteTopology⟩
    have hcont := ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ
    have heq : (fun μ : ProbabilityMeasure Y ↦ f μ j) =
        fun μ : ProbabilityMeasure Y ↦ ∫ y, φ y ∂(μ : Measure Y) := by
      ext μ
      dsimp only [f, φ]
      simp_rw [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
      rw [integral_indicator_one (measurableSet_singleton j), measureToFun_apply]
    rw [heq]
    exact hcont
  have hg_cont : Continuous g := by
    rw [StdSimplex.continuous_iff_toFun_comp_weights_nnreal]
    rw [continuous_pi_iff]
    intro j
    exact ((continuous_apply j).comp hf_cont).subtype_mk _
  have hh_cont : Continuous h := continuous_categoricalMeasure
  have hgh : Function.LeftInverse h g := fun μ ↦ by
    apply ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq
    intro s hs
    have hmeq : categoricalMeasure (g μ) = (μ : Measure Y) := by
      have hm := funToMeasure_eq_categoricalMeasure (f μ) (measureToFun_nonneg _)
        (measureToFun_sum_eq_one _)
      have heq : g μ = funToSimplex (f μ) (measureToFun_nonneg _) (measureToFun_sum_eq_one _) :=
        rfl
      rw [heq, ← hm]
      exact funToMeasure_measureToFun (μ : Measure Y)
    simp [h, hmeq]
  have hhg : Function.RightInverse h g := fun p ↦ by
    ext j
    simp [g, h, f]
  let e₁ : ProbabilityMeasure Y ≃ₜ StdSimplex ℝ≥0 Y :=
    { toFun := g, invFun := h, left_inv := hgh, right_inv := hhg,
      continuous_toFun := hg_cont, continuous_invFun := hh_cont }
  let e₂ : StdSimplex ℝ≥0 Y ≃ₜ simplexSet Y :=
    { toFun := fun p ↦ ⟨fun j ↦ (p.weights j : ℝ),
        ⟨fun j ↦ (p.weights j).coe_nonneg, p.sum_coe_weights⟩⟩
      invFun := fun q ↦ funToSimplex q.1 q.2.1 q.2.2
      left_inv := fun p ↦ by ext j; rfl
      right_inv := fun q ↦ by ext j; rfl
      continuous_toFun := Continuous.subtype_mk
        (continuous_pi fun j ↦ continuous_subtype_val.comp
          (StdSimplex.continuous_weights_apply_nnreal j)) _
      continuous_invFun := StdSimplex.continuous_iff_toFun_comp_weights_nnreal.mpr
        (continuous_pi fun j ↦
          ((continuous_apply j).comp continuous_subtype_val).subtype_mk _) }
  have hc_emb : IsClosedEmbedding f := by
    have hf_eq : f = Subtype.val ∘ (e₁.trans e₂) := by
      ext μ j; rfl
    rw [hf_eq]
    exact (IsClosedEmbedding.subtypeVal (isClosed_simplexSet Y)).comp
      (e₁.trans e₂).isClosedEmbedding
  have himg : f '' (ProbabilityMeasure.toMeasure ⁻¹' 𝓟) = measureToFun '' 𝓟 := by
    ext p
    simp only [Set.mem_image, ProbabilityMeasure.toMeasure]
    constructor
    · rintro ⟨μ, hμ, rfl⟩; exact ⟨μ.1, hμ, rfl⟩
    · rintro ⟨P, hP, rfl⟩
      exact ⟨⟨P, hprob P hP⟩, hP, rfl⟩
  rw [← himg]
  exact hc_emb.isClosed_iff_image_isClosed

/-- The unit simplex `StdSimplex ℝ≥0 Y` is homeomorphic to `ProbabilityMeasure Y` (equipped with
the topology of weak convergence) via `categoricalMeasure`. -/
def simplexHomeomorphProbabilityMeasure [Fintype Y] [MeasurableSpace Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [OpensMeasurableSpace Y]
    [MeasurableSingletonClass Y] :
    StdSimplex ℝ≥0 Y ≃ₜ ProbabilityMeasure Y where
  toFun p := (categoricalMeasure p).toProbabilityMeasure
  invFun μ := funToSimplex (measureToFun (μ : Measure Y))
    (measureToFun_nonneg _) (measureToFun_sum_eq_one _)
  left_inv p := by ext j; simp
  right_inv μ := by
    apply ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq
    intro s _
    have hm : categoricalMeasure (funToSimplex (measureToFun (μ : Measure Y))
        (measureToFun_nonneg _) (measureToFun_sum_eq_one _)) = (μ : Measure Y) := by
      rw [← funToMeasure_eq_categoricalMeasure, funToMeasure_measureToFun]
    simp [hm]
  continuous_toFun := continuous_categoricalMeasure
  continuous_invFun := by
    rw [StdSimplex.continuous_iff_toFun_comp_weights_nnreal, continuous_pi_iff]
    intro j
    let φ : Y →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨Set.indicator ({j} : Set Y) 1, continuous_of_discreteTopology⟩
    have hcont := ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ
    have heq : (fun μ : ProbabilityMeasure Y ↦ (measureToFun (μ : Measure Y) j)) =
        fun μ : ProbabilityMeasure Y ↦ ∫ y, φ y ∂(μ : Measure Y) := by
      ext μ
      dsimp only [φ]
      simp_rw [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
      rw [integral_indicator_one (measurableSet_singleton j), measureToFun_apply]
    have hcont' : Continuous fun μ : ProbabilityMeasure Y ↦ ((μ {j} : ℝ≥0) : ℝ) := by
      convert hcont using 1
      ext μ
      rw [← congrFun heq μ, measureToFun_apply]
      rfl
    exact Continuous.subtype_mk hcont' _

end ProbabilityVectorBridge

section CredalSets

section BasicCredalDefs

/-- A set of measures `𝓟 : Set (Measure Y)` on a measurable space `Y` is a **credal set** if all
its elements are probability measures and its event-probability image `eventFun '' 𝓟` in
`Set Y → ℝ` is closed (under setwise probability convergence) and convex. -/
def IsCredalSet {Y : Type*} [MeasurableSpace Y] (𝓟 : Set (Measure Y)) : Prop :=
  (∀ P ∈ 𝓟, IsProbabilityMeasure P) ∧
    IsClosed (eventFun '' 𝓟) ∧
    Convex ℝ (eventFun '' 𝓟)

/-- Definitional unfolding of `IsCredalSet`. -/
lemma isCredalSet_def {Y : Type*} [MeasurableSpace Y] (𝓟 : Set (Measure Y)) :
    IsCredalSet 𝓟 =
      ((∀ P ∈ 𝓟, IsProbabilityMeasure P) ∧ IsClosed (eventFun '' 𝓟) ∧
        Convex ℝ (eventFun '' 𝓟)) := by rfl

/-- Characterization of `IsCredalSet`. -/
lemma isCredalSet_iff {Y : Type*} [MeasurableSpace Y]
    {𝓟 : Set (Measure Y)} :
    IsCredalSet 𝓟 ↔ (∀ P ∈ 𝓟, IsProbabilityMeasure P) ∧ IsClosed (eventFun '' 𝓟) ∧
      Convex ℝ (eventFun '' 𝓟) := by rfl

/-- Every element of a credal set is a probability measure. -/
lemma IsCredalSet.isProbabilityMeasure {Y : Type*} [MeasurableSpace Y]
    {𝓟 : Set (Measure Y)} (h𝓟 : IsCredalSet 𝓟) {P : Measure Y} (hP : P ∈ 𝓟) :
    IsProbabilityMeasure P := by
  rw [isCredalSet_iff] at h𝓟
  exact h𝓟.1 P hP

/-- The set of extreme elements `ex 𝓟` of `𝓟 : Set (Measure Y)`: measures in `𝓟` whose
event-probability functions are extreme points of `eventFun '' 𝓟`. -/
def extremeMeasures {Y : Type*} [MeasurableSpace Y] (𝓟 : Set (Measure Y)) :
    Set (Measure Y) :=
  { P ∈ 𝓟 | eventFun P ∈ (eventFun '' 𝓟).extremePoints ℝ }

/-- Definitional unfolding of `extremeMeasures`. -/
lemma extremeMeasures_def {Y : Type*} [MeasurableSpace Y] (𝓟 : Set (Measure Y)) :
    extremeMeasures 𝓟 =
      { P ∈ 𝓟 | eventFun P ∈ (eventFun '' 𝓟).extremePoints ℝ } := by rfl

/-- Membership characterization for `extremeMeasures`. -/
lemma mem_extremeMeasures_iff {Y : Type*} [MeasurableSpace Y]
    {𝓟 : Set (Measure Y)} {P : Measure Y} :
    P ∈ extremeMeasures 𝓟 ↔ P ∈ 𝓟 ∧ eventFun P ∈ (eventFun '' 𝓟).extremePoints ℝ := by rfl

/-- Every extreme measure of `𝓟` belongs to `𝓟`. -/
lemma extremeMeasures_subset {Y : Type*} [MeasurableSpace Y] (𝓟 : Set (Measure Y)) :
    extremeMeasures 𝓟 ⊆ 𝓟 := by
  intro P h
  rw [mem_extremeMeasures_iff] at h
  exact h.1

/-- `eventFun '' extremeMeasures 𝓟 = (eventFun '' 𝓟).extremePoints ℝ`. -/
lemma eventFun_image_extremeMeasures {Y : Type*} [MeasurableSpace Y]
    (𝓟 : Set (Measure Y)) :
    eventFun '' extremeMeasures 𝓟 = (eventFun '' 𝓟).extremePoints ℝ := by
  ext F
  simp only [mem_image, mem_extremeMeasures_iff]
  constructor
  · rintro ⟨P, ⟨_, hPex⟩, rfl⟩; exact hPex
  · intro hF
    obtain ⟨P, hP, rfl⟩ := extremePoints_subset hF
    exact ⟨P, ⟨hP, hF⟩, rfl⟩

/-- A **finitely generated credal set** (FGCS) is a credal set with finitely many extreme
elements. -/
def IsFGCS {Y : Type*} [MeasurableSpace Y] (𝓟 : Set (Measure Y)) : Prop :=
  IsCredalSet 𝓟 ∧ (extremeMeasures 𝓟).Finite

/-- Definitional unfolding of `IsFGCS`. -/
lemma isFGCS_def {Y : Type*} [MeasurableSpace Y] (𝓟 : Set (Measure Y)) :
    IsFGCS 𝓟 = (IsCredalSet 𝓟 ∧ (extremeMeasures 𝓟).Finite) := by rfl

/-- Characterization of `IsFGCS`. -/
lemma isFGCS_iff {Y : Type*} [MeasurableSpace Y]
    {𝓟 : Set (Measure Y)} :
    IsFGCS 𝓟 ↔ IsCredalSet 𝓟 ∧ (extremeMeasures 𝓟).Finite := by rfl

/-- Convex hull `Conv(S)` of a set of probability measures `S : Set (Measure Y)`, realized in
`Measure Y`. -/
def credalHull {Y : Type*} [MeasurableSpace Y] (S : Set (Measure Y)) :
    Set (Measure Y) :=
  { P : Measure Y | IsProbabilityMeasure P ∧ eventFun P ∈ convexHull ℝ (eventFun '' S) }

/-- Definitional unfolding of `credalHull`. -/
lemma credalHull_def {Y : Type*} [MeasurableSpace Y] (S : Set (Measure Y)) :
    credalHull S = { P : Measure Y | IsProbabilityMeasure P ∧
      eventFun P ∈ convexHull ℝ (eventFun '' S) } := by rfl

/-- Membership characterization for `credalHull`. -/
lemma mem_credalHull_iff {Y : Type*} [MeasurableSpace Y]
    {S : Set (Measure Y)} {P : Measure Y} :
    P ∈ credalHull S ↔ IsProbabilityMeasure P ∧ eventFun P ∈ convexHull ℝ (eventFun '' S) := by rfl

/-- Every probability measure in `S` belongs to `credalHull S`. -/
lemma subset_credalHull {Y : Type*} [MeasurableSpace Y] {S : Set (Measure Y)}
    (hprob : ∀ P ∈ S, IsProbabilityMeasure P) :
    S ⊆ credalHull S := by
  intro P hP
  rw [mem_credalHull_iff]
  exact ⟨hprob P hP, subset_convexHull ℝ (eventFun '' S) ⟨P, hP, rfl⟩⟩

end BasicCredalDefs

section FiniteCredalProperties

private def finSumLiftLinearMap (Y : Type*) [Fintype Y] :
    (Y → ℝ) →ₗ[ℝ] (Set Y → ℝ) where
  toFun p A := ∑ j : Y, A.indicator p j
  map_add' p q := by ext A; simp [Set.indicator_add', Finset.sum_add_distrib]
  map_smul' c p := by
    classical
    ext A
    simp [Set.indicator_apply, mul_ite, Finset.mul_sum]

private lemma finSumLiftLinearMap_eq_sum_toFinset {Y : Type*} [Fintype Y] (p : Y → ℝ)
    (A : Set Y) [Fintype A] :
    finSumLiftLinearMap Y p A = ∑ j ∈ A.toFinset, p j := by
  classical
  simp only [finSumLiftLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_apply,
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp

private lemma finSumLiftLinearMap_singleton {Y : Type*} [Fintype Y] (p : Y → ℝ) (j : Y) :
    finSumLiftLinearMap Y p {j} = p j := by
  classical
  rw [finSumLiftLinearMap_eq_sum_toFinset]
  simp

private lemma continuous_finSumLiftLinearMap (Y : Type*) [Fintype Y] :
    Continuous (finSumLiftLinearMap Y) := by
  classical
  rw [continuous_pi_iff]
  intro A
  simp_rw [finSumLiftLinearMap_eq_sum_toFinset]
  fun_prop

private lemma finSumLiftLinearMap_inj {Y : Type*} [Fintype Y] :
    Function.Injective (finSumLiftLinearMap Y) := fun p q hpq ↦ by
  ext j
  have hj := congrFun hpq {j}
  rwa [finSumLiftLinearMap_singleton, finSumLiftLinearMap_singleton] at hj

private lemma finSumLiftLinearMap_measureToFun {Y : Type*} [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (Q : Measure Y) [IsFiniteMeasure Q] :
    finSumLiftLinearMap Y (measureToFun Q) = eventFun Q := by
  classical
  ext A
  rw [finSumLiftLinearMap_eq_sum_toFinset, eventFun_apply,
    ← measureReal_eq_sum_measureToFun Q A.toFinset, Set.coe_toFinset]

private lemma eventFun_image_eq_finSumLift {Y : Type*} [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {S : Set (Measure Y)}
    (hprob : ∀ Q ∈ S, IsProbabilityMeasure Q) :
    eventFun '' S = finSumLiftLinearMap Y '' (measureToFun '' S) := by
  ext F
  simp only [Set.mem_image]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    have _ := hprob Q hQ
    exact ⟨measureToFun Q, ⟨Q, hQ, rfl⟩, finSumLiftLinearMap_measureToFun Q⟩
  · rintro ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
    have _ := hprob Q hQ
    exact ⟨Q, hQ, (finSumLiftLinearMap_measureToFun Q).symm⟩

variable {Y : Type*} [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- On a finite measurable singleton space, `IsCredalSet 𝓟` is equivalent to closedness and
convexity of `measureToFun '' 𝓟` in `Y → ℝ`. -/
theorem isCredalSet_iff_measureToFun {𝓟 : Set (Measure Y)} :
    IsCredalSet 𝓟 ↔
      (∀ P ∈ 𝓟, IsProbabilityMeasure P) ∧
        IsClosed (measureToFun '' 𝓟) ∧
        Convex ℝ (measureToFun '' 𝓟) := by
  let _ := Fintype.ofFinite Y
  rw [isCredalSet_iff]
  refine and_congr_right fun hprob ↦ ?_
  let L := finSumLiftLinearMap Y
  let R : (Set Y → ℝ) →ₗ[ℝ] (Y → ℝ) :=
    { toFun := fun F j ↦ F {j}, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hRL : ∀ p : Y → ℝ, R (L p) = p := fun p ↦ by
    ext j; exact finSumLiftLinearMap_singleton p j
  have himgL : eventFun '' 𝓟 = L '' (measureToFun '' 𝓟) :=
    eventFun_image_eq_finSumLift hprob
  have himgR : measureToFun '' 𝓟 = R '' (eventFun '' 𝓟) := by
    rw [← Set.image_comp]; rfl
  have hpreL : measureToFun '' 𝓟 = L ⁻¹' (eventFun '' 𝓟) := by
    ext p
    simp only [Set.mem_preimage, himgL, Set.mem_image]
    constructor
    · rintro ⟨P, hP, rfl⟩; exact ⟨measureToFun P, ⟨P, hP, rfl⟩, rfl⟩
    · rintro ⟨q, hq, hLq⟩
      rwa [← finSumLiftLinearMap_inj hLq]
  have hinter : eventFun '' 𝓟 = R ⁻¹' (measureToFun '' 𝓟) ∩ {F | L (R F) = F} := by
    ext F
    simp only [himgL, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    change (∃ p ∈ measureToFun '' 𝓟, L p = F) ↔ R F ∈ measureToFun '' 𝓟 ∧ L (R F) = F
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [hRL p]
      exact ⟨hp, rfl⟩
    · rintro ⟨hRF, hLRF⟩
      exact ⟨R F, hRF, hLRF⟩
  have hL_cont : Continuous L := continuous_finSumLiftLinearMap Y
  have hR_cont : Continuous R :=
    continuous_pi fun j ↦ continuous_apply {j}
  refine ⟨fun ⟨hc, hconv⟩ ↦ ⟨?_, ?_⟩, fun ⟨hc, hconv⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [hpreL]; exact hc.preimage hL_cont
  · rw [himgR]; exact hconv.linear_image R
  · rw [hinter]
    exact (hc.preimage hR_cont).inter (isClosed_eq (hL_cont.comp hR_cont) continuous_id)
  · rw [himgL]; exact hconv.linear_image L

/-- On a finite measurable singleton space, when `S` consists of probability measures, membership
in `credalHull S` is equivalent to `measureToFun P ∈ convexHull ℝ (measureToFun '' S)`. -/
theorem mem_credalHull_iff_measureToFun {S : Set (Measure Y)}
    (hprob : ∀ Q ∈ S, IsProbabilityMeasure Q) {P : Measure Y} :
    P ∈ credalHull S ↔
      IsProbabilityMeasure P ∧ measureToFun P ∈ convexHull ℝ (measureToFun '' S) := by
  classical
  let _ := Fintype.ofFinite Y
  rw [mem_credalHull_iff]
  refine and_congr_right fun hP ↦ ?_
  rw [← finSumLiftLinearMap_measureToFun P, eventFun_image_eq_finSumLift hprob,
    ← (finSumLiftLinearMap Y).image_convexHull, finSumLiftLinearMap_inj.mem_set_image]

/-- On a finite measurable singleton space, when `𝓟` consists of probability measures, extreme
measures are characterized by `measureToFun P ∈ (measureToFun '' 𝓟).extremePoints ℝ`. -/
theorem mem_extremeMeasures_iff_measureToFun {𝓟 : Set (Measure Y)}
    (hprob : ∀ Q ∈ 𝓟, IsProbabilityMeasure Q) {P : Measure Y} :
    P ∈ extremeMeasures 𝓟 ↔
      P ∈ 𝓟 ∧ measureToFun P ∈ (measureToFun '' 𝓟).extremePoints ℝ := by
  classical
  let _ := Fintype.ofFinite Y
  rw [mem_extremeMeasures_iff]
  refine and_congr_right fun hP ↦ ?_
  have _ := hprob P hP
  let L := finSumLiftLinearMap Y
  have hL_inj : Function.Injective L := finSumLiftLinearMap_inj
  rw [← finSumLiftLinearMap_measureToFun P, eventFun_image_eq_finSumLift hprob,
    mem_extremePoints, mem_extremePoints, hL_inj.mem_set_image]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hex q₁ hq₁ q₂ hq₂ hseg
    have hsegL : L (measureToFun P) ∈ openSegment ℝ (L q₁) (L q₂) := by
      rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
      exact ⟨a, b, ha, hb, hab, by rw [← hcomb, map_add, map_smul, map_smul]⟩
    obtain ⟨h1, h2⟩ :=
      hex (L q₁) (Set.mem_image_of_mem L hq₁) (L q₂) (Set.mem_image_of_mem L hq₂) hsegL
    exact ⟨hL_inj h1, hL_inj h2⟩
  · intro hex F₁ hF₁ F₂ hF₂ hsegL
    obtain ⟨q₁, hq₁, rfl⟩ := hF₁
    obtain ⟨q₂, hq₂, rfl⟩ := hF₂
    have hseg : measureToFun P ∈ openSegment ℝ q₁ q₂ := by
      rcases hsegL with ⟨a, b, ha, hb, hab, hcomb⟩
      refine ⟨a, b, ha, hb, hab, hL_inj ?_⟩
      rw [map_add, map_smul, map_smul, hcomb]
    obtain ⟨rfl, rfl⟩ := hex q₁ hq₁ q₂ hq₂ hseg
    exact ⟨rfl, rfl⟩

/-- When `𝓟` consists of probability measures on a finite measurable singleton space,
`measureToFun '' extremeMeasures 𝓟 = (measureToFun '' 𝓟).extremePoints ℝ`. -/
lemma measureToFun_image_extremeMeasures {𝓟 : Set (Measure Y)}
    (hprob : ∀ Q ∈ 𝓟, IsProbabilityMeasure Q) :
    measureToFun '' extremeMeasures 𝓟 = (measureToFun '' 𝓟).extremePoints ℝ := by
  ext p
  simp only [mem_image, mem_extremeMeasures_iff_measureToFun hprob]
  constructor
  · rintro ⟨P, ⟨_, hPex⟩, rfl⟩; exact hPex
  · intro hp
    obtain ⟨P, hP, rfl⟩ := extremePoints_subset hp
    exact ⟨P, ⟨hP, hp⟩, rfl⟩

/-- The image `measureToFun '' 𝓟` of a credal set is compact. -/
theorem IsCredalSet.isCompact_image {𝓟 : Set (Measure Y)} (h𝓟 : IsCredalSet 𝓟) :
    IsCompact (measureToFun '' 𝓟) := by
  let _ := Fintype.ofFinite Y
  have hsub : measureToFun '' 𝓟 ⊆ simplexSet Y := by
    rintro _ ⟨P, hP, rfl⟩
    have := h𝓟.isProbabilityMeasure hP
    exact measureToFun_mem_simplexSet P
  exact (isCompact_simplexSet Y).of_isClosed_subset
    (isCredalSet_iff_measureToFun.mp h𝓟).2.1 hsub

/-- By the Krein–Milman lemma, every nonempty credal set has at least one extreme element. -/
theorem IsCredalSet.extremeMeasures_nonempty {𝓟 : Set (Measure Y)} (h𝓟 : IsCredalSet 𝓟)
    (hne : 𝓟.Nonempty) : (extremeMeasures 𝓟).Nonempty := by
  obtain ⟨p, hp⟩ := h𝓟.isCompact_image.extremePoints_nonempty (hne.image measureToFun)
  rw [← measureToFun_image_extremeMeasures h𝓟.1] at hp
  obtain ⟨P, hP, _⟩ := hp
  exact ⟨P, hP⟩

/-- When `S` consists of probability measures, `measureToFun '' credalHull S = convexHull ℝ
(measureToFun '' S)`. -/
theorem measureToFun_image_credalHull {S : Set (Measure Y)}
    (hprob : ∀ P ∈ S, IsProbabilityMeasure P) :
    measureToFun '' credalHull S = convexHull ℝ (measureToFun '' S) := by
  let _ := Fintype.ofFinite Y
  ext p
  simp only [mem_image, mem_credalHull_iff_measureToFun hprob]
  constructor
  · rintro ⟨P, ⟨_, hP⟩, rfl⟩; exact hP
  · intro hp
    have hsub : measureToFun '' S ⊆ simplexSet Y := by
      rintro _ ⟨Q, hQ, rfl⟩
      have := hprob Q hQ
      exact measureToFun_mem_simplexSet Q
    have hp_simp : p ∈ simplexSet Y := convexHull_min hsub (convex_simplexSet Y) hp
    have hP_prob : IsProbabilityMeasure (funToMeasure p) :=
      isProbabilityMeasure_funToMeasure hp_simp.1 hp_simp.2
    refine ⟨funToMeasure p, ⟨hP_prob, ?_⟩, measureToFun_funToMeasure hp_simp.1⟩
    rwa [measureToFun_funToMeasure hp_simp.1]

/-- Any finite collection of probability measures generates an FGCS `credalHull S`, with all
extreme elements lying inside `S`. -/
theorem isFGCS_credalHull {S : Set (Measure Y)} (hfin : S.Finite)
    (hprob : ∀ P ∈ S, IsProbabilityMeasure P) : IsFGCS (credalHull S) := by
  have himg : measureToFun '' credalHull S = convexHull ℝ (measureToFun '' S) :=
    measureToFun_image_credalHull hprob
  have hcomp_S : IsCompact (measureToFun '' S) := (hfin.image measureToFun).isCompact
  have hcomp_hull : IsCompact (convexHull ℝ (measureToFun '' S)) := hcomp_S.convexHull
  have hcredal : IsCredalSet (credalHull S) := by
    rw [isCredalSet_iff_measureToFun]
    refine ⟨fun _ hP ↦ hP.1, ?_, ?_⟩
    · rw [himg]; exact hcomp_hull.isClosed
    · rw [himg]; exact convex_convexHull ℝ _
  refine ⟨hcredal, ?_⟩
  have hsub : extremeMeasures (credalHull S) ⊆ S := by
    intro P hP
    obtain ⟨hPmem, hPex⟩ :=
      (mem_extremeMeasures_iff_measureToFun fun _ (h : _ ∈ credalHull S) ↦ h.1).mp hP
    rw [himg] at hPex
    have hpS := extremePoints_convexHull_subset hPex
    obtain ⟨Q, hQS, hQP⟩ := hpS
    have := hPmem.1
    have := hprob Q hQS
    rwa [measureToFun_inj_of_isFiniteMeasure hQP] at hQS
  exact hfin.subset hsub

/-- Extreme elements of `credalHull S` are always contained in `S` when `S` consists of
probability measures. -/
theorem extremeMeasures_credalHull_subset {S : Set (Measure Y)}
    (hprob : ∀ P ∈ S, IsProbabilityMeasure P) : extremeMeasures (credalHull S) ⊆ S := by
  intro P hP
  obtain ⟨hPmem, hPex⟩ :=
    (mem_extremeMeasures_iff_measureToFun fun _ (h : _ ∈ credalHull S) ↦ h.1).mp hP
  rw [measureToFun_image_credalHull hprob] at hPex
  obtain ⟨Q, hQS, hQP⟩ := extremePoints_convexHull_subset hPex
  have := hPmem.1
  have := hprob Q hQS
  rwa [measureToFun_inj_of_isFiniteMeasure hQP] at hQS

/-- **Krein–Milman representation of FGCS**: every finitely generated credal set equals the convex
hull of its extreme elements. -/
theorem isFGCS_eq_credalHull_extremeMeasures {𝓟 : Set (Measure Y)} (h𝓟 : IsFGCS 𝓟) :
    𝓟 = credalHull (extremeMeasures 𝓟) := by
  have hkm := closure_convexHull_extremePoints h𝓟.1.isCompact_image
    (isCredalSet_iff_measureToFun.mp h𝓟.1).2.2
  have hfin_ex : ((measureToFun '' 𝓟).extremePoints ℝ).Finite := by
    rw [← measureToFun_image_extremeMeasures h𝓟.1.1]
    exact h𝓟.2.image measureToFun
  have hclosed_hull : IsClosed (convexHull ℝ ((measureToFun '' 𝓟).extremePoints ℝ)) :=
    (hfin_ex.isCompact.convexHull).isClosed
  rw [hclosed_hull.closure_eq] at hkm
  have himg_ex : measureToFun '' credalHull (extremeMeasures 𝓟) = measureToFun '' 𝓟 := by
    rw [measureToFun_image_credalHull fun P hP ↦ h𝓟.1.isProbabilityMeasure
        (extremeMeasures_subset 𝓟 hP),
      measureToFun_image_extremeMeasures h𝓟.1.1, hkm]
  ext P
  refine ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩
  · have hmem : measureToFun P ∈ measureToFun '' credalHull (extremeMeasures 𝓟) :=
      himg_ex ▸ ⟨P, hP, rfl⟩
    obtain ⟨Q, hQ, hQP⟩ := hmem
    have := h𝓟.1.isProbabilityMeasure hP
    have := hQ.1
    rwa [← measureToFun_inj_of_isFiniteMeasure hQP]
  · have hmem : measureToFun P ∈ measureToFun '' 𝓟 := himg_ex ▸ ⟨P, hP, rfl⟩
    obtain ⟨Q, hQ, hQP⟩ := hmem
    have := hP.1
    have := h𝓟.1.isProbabilityMeasure hQ
    rwa [← measureToFun_inj_of_isFiniteMeasure hQP]

/-- Convex-hull membership in `credalHull S` gives a concrete finite convex combination identity on
every event `A : Set Y`. -/
lemma exists_convex_comb_of_mem_credalHull {S : Set (Measure Y)}
    (hprob : ∀ Q ∈ S, IsProbabilityMeasure Q) {P : Measure Y} (hP : P ∈ credalHull S) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (Q : Fin n → Measure Y),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, Q i ∈ S) ∧
        ∀ A : Set Y, P.real A = ∑ i, w i * (Q i).real A := by
  let _ := Fintype.ofFinite Y
  rw [mem_credalHull_iff_measureToFun hprob, mem_convexHull_iff_exists_fintype] at hP
  obtain ⟨hP_prob, κ, hfinκ, w0, z0, hw0, hw1, hz, hsum⟩ := hP
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let w : Fin (Fintype.card κ) → ℝ := fun i ↦ w0 (e i)
  let z : Fin (Fintype.card κ) → (Y → ℝ) := fun i ↦ z0 (e i)
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ hw0 (e i)
  have hw_sum : ∑ i, w i = 1 := by simpa [w, e.sum_comp] using hw1
  choose Q hQS hQz using fun i ↦ hz (e i)
  refine ⟨Fintype.card κ, w, Q, hw_nn, hw_sum, hQS, fun A ↦ ?_⟩
  classical
  let sA : Finset Y := A.toFinset
  have hA_eq : (sA : Set Y) = A := Set.coe_toFinset A
  have hP_sum : P.real A = ∑ j ∈ sA, measureToFun P j := by
    rw [← hA_eq, measureReal_eq_sum_measureToFun]
  have hQ_sum : ∀ i, (Q i).real A = ∑ j ∈ sA, measureToFun (Q i) j := fun i ↦ by
    have := hprob (Q i) (hQS i)
    rw [← hA_eq, measureReal_eq_sum_measureToFun]
  have hcoord : ∀ j, measureToFun P j = ∑ i, w i * measureToFun (Q i) j := fun j ↦ by
    have := congrFun hsum j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this, ← e.sum_comp (fun k ↦ w0 k * z0 k j)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hQz i]
  rw [hP_sum]
  simp_rw [hcoord, hQ_sum, Finset.mul_sum]
  exact Finset.sum_comm

end FiniteCredalProperties

section LikelihoodAndPredictiveCredal

variable {Y : Type*}

/-- Training-set Categorical likelihood function $\pi \mapsto \prod_{j} \pi_j^{c_j}$ induced by
counts or virtual counts `c : Y → ℝ`. -/
def likelihoodFun [Fintype Y] (c : Y → ℝ) (π : EuclideanSpace ℝ Y) : ℝ :=
  ∏ j, π j ^ c j

/-- Definitional unfolding of `likelihoodFun`. -/
lemma likelihoodFun_def [Fintype Y] (c : Y → ℝ) (π : EuclideanSpace ℝ Y) :
    likelihoodFun c π = ∏ j, π j ^ c j := by rfl

/-- Normalizing-flow likelihood convex hull $\mathcal{P}_{\mathrm{lik}} =
\mathrm{Conv}(\{\pi \mapsto \prod_j \pi_j^{n_{s,j}^{\mathrm{virt}}}\}_{s})$. -/
def likelihoodCredalSet {ι : Type*} [Fintype Y] (n : Y → ℝ) (q : ι → Y → ℝ) :
    Set (EuclideanSpace ℝ Y → ℝ) :=
  convexHull ℝ (Set.range fun s ↦ likelihoodFun (virtualCounts n (q s)))

/-- Definitional unfolding of `likelihoodCredalSet`. -/
lemma likelihoodCredalSet_def {ι : Type*} [Fintype Y] (n : Y → ℝ) (q : ι → Y → ℝ) :
    likelihoodCredalSet n q =
      convexHull ℝ (Set.range fun s ↦ likelihoodFun (virtualCounts n (q s))) := by rfl

/-- Updating the uniform Dirichlet prior `dirichletMeasure uniformDirichletPrior` with likelihood
`s` produces `dirichletMeasure (posteriorParams uniformDirichletPrior (virtualCounts n (q s)))`. -/
theorem weighted_uniformDirichletPrior_likelihoodFun {ι : Type*} [Fintype Y] [Nonempty Y]
    {n : Y → ℝ} {q : ι → Y → ℝ} (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j) (s : ι) :
    (dirichletMeasure uniformDirichletPrior).weighted
        (fun π ↦ Real.toNNReal (likelihoodFun (virtualCounts n (q s)) π)) =
      dirichletMeasure (posteriorParams uniformDirichletPrior (virtualCounts n (q s))) :=
  weighted_dirichletMeasure_prod_rpow uniformDirichletPrior_pos
    (virtualCounts_nonneg hn (hq s))

/-- The predictive Categorical weights `nfPredictiveSimplex hn (hq s)` match the Dirichlet
posterior expectations induced by the likelihood generator `s`. -/
theorem nfPredictiveSimplex_eq_dirichletMean {ι : Type*} [Fintype Y] [Nonempty Y]
    {n : Y → ℝ} {q : ι → Y → ℝ} (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j)
    (s : ι) (j : Y) :
    ((nfPredictiveSimplex hn (hq s)).weights j : ℝ) =
      ∫ π, π j ∂(dirichletMeasure uniformDirichletPrior).weighted
        (fun π ↦ Real.toNNReal (likelihoodFun (virtualCounts n (q s)) π)) := by
  rw [weighted_uniformDirichletPrior_likelihoodFun hn hq s, nfPredictiveSimplex_def]
  exact posteriorPredictiveSimplex_eq_dirichletMean uniformDirichletPrior
    (virtualCounts n (q s)) uniformDirichletPrior_pos (virtualCounts_nonneg hn (hq s)) j

/-- Normalizing-flow ensemble predictive credal set `P_pred = Conv({Cat(π'_s)}_{s})`. -/
def predictiveCredalSet {ι : Type*} [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    (n : Y → ℝ) (q : ι → Y → ℝ) (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j) :
    Set (Measure Y) :=
  credalHull (Set.range fun s ↦ nfPredictiveMeasure hn (hq s))

/-- Definitional unfolding of `predictiveCredalSet`. -/
lemma predictiveCredalSet_def {ι : Type*} [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    (n : Y → ℝ) (q : ι → Y → ℝ) (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j) :
    predictiveCredalSet n q hn hq =
      credalHull (Set.range fun s ↦ nfPredictiveMeasure hn (hq s)) := by rfl

/-- Every `predictiveCredalSet` over a finite ensemble index type `ι` is an FGCS. -/
theorem predictiveCredalSet_isFGCS {ι : Type*} [Finite ι] [Fintype Y] [Nonempty Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (n : Y → ℝ) (q : ι → Y → ℝ)
    (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j) :
    IsFGCS (predictiveCredalSet n q hn hq) := by
  refine isFGCS_credalHull (Set.finite_range _) ?_
  rintro _ ⟨s, rfl⟩
  dsimp only
  rw [nfPredictiveMeasure_def]
  infer_instance

/-- Every extreme point of `predictiveCredalSet` is one of the ensemble members `Cat(π'_s)`. -/
theorem extremeMeasures_predictiveCredalSet_subset {ι : Type*} [Fintype Y] [Nonempty Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (n : Y → ℝ) (q : ι → Y → ℝ)
    (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j) :
    extremeMeasures (predictiveCredalSet n q hn hq) ⊆
      Set.range fun s ↦ nfPredictiveMeasure hn (hq s) := by
  refine extremeMeasures_credalHull_subset ?_
  rintro _ ⟨s, rfl⟩
  dsimp only
  rw [nfPredictiveMeasure_def]
  infer_instance

/-- Every `predictiveCredalSet` over a nonempty finite ensemble has nonempty extreme set. -/
theorem extremeMeasures_predictiveCredalSet_nonempty {ι : Type*} [Finite ι] [Nonempty ι]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (n : Y → ℝ) (q : ι → Y → ℝ) (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j) :
    (extremeMeasures (predictiveCredalSet n q hn hq)).Nonempty :=
  (predictiveCredalSet_isFGCS n q hn hq).1.extremeMeasures_nonempty
    ⟨_, subset_credalHull
      (by rintro _ ⟨s, rfl⟩; dsimp only; rw [nfPredictiveMeasure_def]; infer_instance)
      ⟨Classical.arbitrary ι, rfl⟩⟩

private noncomputable def likelihoodNormConst {ι Y : Type*} [Fintype Y]
    (n : Y → ℝ) (q : ι → Y → ℝ) (s : ι) : ℝ≥0∞ :=
  ∫⁻ π, (Real.toNNReal (likelihoodFun (virtualCounts n (q s)) π) : ℝ≥0∞)
    ∂dirichletMeasure uniformDirichletPrior

private lemma likelihoodFun_ae_bounds {ι Y : Type*} [Fintype Y]
    {n : Y → ℝ} {q : ι → Y → ℝ} (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j) (s : ι) :
    ∀ᵐ π ∂dirichletMeasure uniformDirichletPrior,
      0 < likelihoodFun (virtualCounts n (q s)) π ∧
        likelihoodFun (virtualCounts n (q s)) π ≤ 1 := by
  let μ : Measure (EuclideanSpace ℝ Y) := dirichletMeasure uniformDirichletPrior
  have hae_pos : ∀ᵐ π ∂μ, ∀ j, 0 < π j := ae_pos_dirichletMeasure
  have hae_sum : ∀ᵐ π ∂μ, ∑ j, π j = 1 := ae_sum_eq_one_dirichletMeasure
  filter_upwards [hae_pos, hae_sum] with π hpos hsum
  have hunit : ∀ j, 0 < π j ∧ π j ≤ 1 := fun j ↦ by
    refine ⟨hpos j, ?_⟩
    rw [← hsum]
    exact Finset.single_le_sum (fun l _ ↦ (hpos l).le) (Finset.mem_univ j)
  dsimp only [likelihoodFun]
  constructor
  · exact Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hunit j).1 _
  · exact Finset.prod_le_one₀ (fun j _ ↦ Real.rpow_nonneg (hunit j).1.le _)
      fun j _ ↦ Real.rpow_le_one (hunit j).1.le (hunit j).2 (virtualCounts_nonneg hn (hq s) j)

private lemma likelihoodNormConst_pos_ne_top {ι Y : Type*} [Fintype Y] [Nonempty Y]
    {n : Y → ℝ} {q : ι → Y → ℝ} (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j) (s : ι) :
    0 < likelihoodNormConst n q s ∧ likelihoodNormConst n q s ≠ ⊤ ∧
      0 < (likelihoodNormConst n q s).toReal := by
  let μ : Measure (EuclideanSpace ℝ Y) := dirichletMeasure uniformDirichletPrior
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_dirichletMeasure uniformDirichletPrior_pos
  let w_gen : EuclideanSpace ℝ Y → ℝ≥0 :=
    fun π ↦ Real.toNNReal (likelihoodFun (virtualCounts n (q s)) π)
  have hm_w : Measurable w_gen := by
    have hm_L : Measurable (likelihoodFun (virtualCounts n (q s))) := by
      unfold likelihoodFun
      fun_prop
    exact hm_L.real_toNNReal
  have hbounds := likelihoodFun_ae_bounds hn hq s
  have hpos : 0 < likelihoodNormConst n q s := by
    by_contra hle
    have hzero : likelihoodNormConst n q s = 0 := le_antisymm (not_lt.mp hle) bot_le
    have hae0 : (fun π ↦ (w_gen π : ℝ≥0∞)) =ᵐ[μ] 0 :=
      (lintegral_eq_zero_iff hm_w.coe_nnreal_ennreal).mp hzero
    have hbot : ∀ᵐ π ∂μ, False := by
      filter_upwards [hae0, hbounds] with π h0 hpos'
      have hne : (w_gen π : ℝ≥0∞) ≠ 0 := by
        simp only [w_gen, ne_eq, ENNReal.coe_eq_zero, Real.toNNReal_eq_zero]
        exact not_le.mpr hpos'.1
      exact hne h0
    have hμ0 : μ = 0 := by simpa using hbot
    have h0 := congrArg (fun ν : Measure (EuclideanSpace ℝ Y) ↦ ν Set.univ) hμ0
    rw [measure_univ] at h0
    simp at h0
  have hne_top : likelihoodNormConst n q s ≠ ⊤ := by
    have hle : likelihoodNormConst n q s ≤ ∫⁻ _ : EuclideanSpace ℝ Y, 1 ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hbounds] with π hπ
      exact ENNReal.coe_le_one_iff.mpr (Real.toNNReal_le_iff_le_coe.mpr hπ.2)
    rw [lintegral_const, measure_univ, mul_one] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  exact ⟨hpos, hne_top, ENNReal.toReal_pos hpos.ne' hne_top⟩

private lemma posteriorPredictive_convexComb_eq {ι κ Y : Type*} [Fintype Y] [Nonempty Y]
    [Fintype κ] {n : Y → ℝ} {q : ι → Y → ℝ} (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j)
    {β : κ → ℝ} (hβ0 : ∀ i, 0 ≤ β i) (hβ1 : ∑ i, β i = 1) (idx : κ → ι)
    {L : EuclideanSpace ℝ Y → ℝ}
    (hL_eval : ∀ π, L π = ∑ i, β i * likelihoodFun (virtualCounts n (q (idx i))) π) :
    let Z_tot := ∑ i, β i * (likelihoodNormConst n q (idx i)).toReal
    0 < Z_tot ∧
      ∀ j, ∫ π, π j ∂(dirichletMeasure uniformDirichletPrior).weighted
        (fun π ↦ Real.toNNReal (L π)) =
        ∑ i, (β i * (likelihoodNormConst n q (idx i)).toReal / Z_tot) *
          ((nfPredictiveSimplex hn (hq (idx i))).weights j : ℝ) := by
  classical
  let μ : Measure (EuclideanSpace ℝ Y) := dirichletMeasure uniformDirichletPrior
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_dirichletMeasure uniformDirichletPrior_pos
  have hae_pos : ∀ᵐ π ∂μ, ∀ j, 0 < π j := ae_pos_dirichletMeasure
  have hae_sum : ∀ᵐ π ∂μ, ∑ j, π j = 1 := ae_sum_eq_one_dirichletMeasure
  have hae_unit : ∀ᵐ π ∂μ, ∀ j, 0 < π j ∧ π j ≤ 1 := by
    filter_upwards [hae_pos, hae_sum] with π hpos hsum j
    refine ⟨hpos j, ?_⟩
    rw [← hsum]
    exact Finset.single_le_sum (fun l _ ↦ (hpos l).le) (Finset.mem_univ j)
  let L_gen : ι → EuclideanSpace ℝ Y → ℝ := fun s π ↦ likelihoodFun (virtualCounts n (q s)) π
  let w_gen : ι → EuclideanSpace ℝ Y → ℝ≥0 := fun s π ↦ Real.toNNReal (L_gen s π)
  have hm_L : ∀ s, Measurable (L_gen s) := fun s ↦ by
    dsimp only [L_gen, likelihoodFun]
    fun_prop
  have hm_w : ∀ s, Measurable (w_gen s) := fun s ↦ (hm_L s).real_toNNReal
  have hL_ae_bounds : ∀ s, ∀ᵐ π ∂μ, 0 < L_gen s π ∧ L_gen s π ≤ 1 :=
    fun s ↦ likelihoodFun_ae_bounds hn hq s
  let Z : ι → ℝ≥0∞ := fun s ↦ likelihoodNormConst n q s
  have hZ_pos : ∀ s, 0 < Z s := fun s ↦ (likelihoodNormConst_pos_ne_top hn hq s).1
  have hZ_ne_top : ∀ s, Z s ≠ ⊤ := fun s ↦ (likelihoodNormConst_pos_ne_top hn hq s).2.1
  have hZ_real_pos : ∀ s, 0 < (Z s).toReal :=
    fun s ↦ (likelihoodNormConst_pos_ne_top hn hq s).2.2
  have h_eval_int : ∀ s j,
      ∫ π, (w_gen s π : ℝ) * π j ∂μ =
        (Z s).toReal * ((nfPredictiveSimplex hn (hq s)).weights j : ℝ) := fun s j ↦ by
    have hmean := nfPredictiveSimplex_eq_dirichletMean hn hq s j
    rw [show (dirichletMeasure uniformDirichletPrior).weighted
        (fun π ↦ Real.toNNReal (likelihoodFun (virtualCounts n (q s)) π)) =
        μ.weighted (w_gen s) from rfl] at hmean
    rw [Measure.integral_weighted (hm_w s).aemeasurable] at hmean
    simp only [NNReal.smul_def, smul_eq_mul] at hmean
    change ((nfPredictiveSimplex hn (hq s)).weights j : ℝ) =
      (Z s).toReal⁻¹ * ∫ π, (w_gen s π : ℝ) * π j ∂μ at hmean
    rw [hmean, ← mul_assoc, mul_inv_cancel₀ (hZ_real_pos s).ne', one_mul]
  let wL : EuclideanSpace ℝ Y → ℝ≥0 := fun π ↦ Real.toNNReal (L π)
  have hm_wL : Measurable wL := by
    have hmL : Measurable L := by
      have : L = fun π ↦ ∑ i, β i * L_gen (idx i) π := funext hL_eval
      rw [this]
      fun_prop
    exact hmL.real_toNNReal
  have hwL_ae : (fun π ↦ (wL π : ℝ≥0∞)) =ᵐ[μ]
      fun π ↦ ∑ i, ENNReal.ofReal (β i) * (w_gen (idx i) π : ℝ≥0∞) := by
    have hae_all : ∀ᵐ π ∂μ, ∀ i, 0 < L_gen (idx i) π :=
      ae_all_iff.mpr fun i ↦ (hL_ae_bounds (idx i)).mono fun _ h ↦ h.1
    filter_upwards [hae_all] with π hpos
    have hnn : ∀ i ∈ (Finset.univ : Finset κ), 0 ≤ β i * L_gen (idx i) π :=
      fun i _ ↦ mul_nonneg (hβ0 i) (hpos i).le
    change ENNReal.ofReal (L π) = ∑ i, ENNReal.ofReal (β i) * ENNReal.ofReal (L_gen (idx i) π)
    rw [hL_eval π, ENNReal.ofReal_sum_of_nonneg hnn]
    exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (hβ0 i)
  let Z_tot : ℝ≥0∞ := ∫⁻ π, (wL π : ℝ≥0∞) ∂μ
  have hZ_tot_eq : Z_tot = ∑ i, ENNReal.ofReal (β i) * Z (idx i) := by
    dsimp only [Z_tot]
    rw [lintegral_congr_ae hwL_ae,
      lintegral_finsetSum (Finset.univ : Finset κ)
        (f := fun i π ↦ ENNReal.ofReal (β i) * (w_gen (idx i) π : ℝ≥0∞))
        fun i _ ↦ (Measurable.ennreal_ofReal measurable_const).mul
          (hm_w (idx i)).coe_nnreal_ennreal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lintegral_const_mul _ (hm_w (idx i)).coe_nnreal_ennreal]
    rfl
  have hZ_tot_ne_top : Z_tot ≠ ⊤ := by
    rw [hZ_tot_eq, ENNReal.sum_ne_top]
    intro i _
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hZ_ne_top (idx i))
  have hZ_tot_pos : 0 < Z_tot := by
    have hex : ∃ i₀ : κ, 0 < β i₀ := by
      by_contra hno
      push Not at hno
      have h0 : ∑ i, β i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hno i) (hβ0 i)
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    rw [hZ_tot_eq]
    refine lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hi₀).ne' (hZ_pos (idx i₀)).ne')
      ?_
    exact Finset.single_le_sum (f := fun i ↦ ENNReal.ofReal (β i) * Z (idx i))
      (fun _ _ ↦ bot_le) (Finset.mem_univ i₀)
  have hZ_tot_real_pos : 0 < Z_tot.toReal :=
    ENNReal.toReal_pos hZ_tot_pos.ne' hZ_tot_ne_top
  have hZ_tot_real_eq : Z_tot.toReal = ∑ i, β i * (Z (idx i)).toReal := by
    rw [hZ_tot_eq, ENNReal.toReal_sum fun i _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hZ_ne_top (idx i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hβ0 i)]
  have hwL_real_ae : ∀ᵐ π ∂μ, (wL π : ℝ) = ∑ i, β i * (w_gen (idx i) π : ℝ) := by
    have hae_all : ∀ᵐ π ∂μ, ∀ i, 0 < L_gen (idx i) π :=
      ae_all_iff.mpr fun i ↦ (hL_ae_bounds (idx i)).mono fun _ h ↦ h.1
    filter_upwards [hae_all] with π hpos
    have hnn : 0 ≤ ∑ i, β i * L_gen (idx i) π :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hβ0 i) (hpos i).le
    calc
      (wL π : ℝ) = ∑ i, β i * L_gen (idx i) π := by
        dsimp only [wL]
        rw [hL_eval π, Real.coe_toNNReal _ hnn]
      _ = ∑ i, β i * (w_gen (idx i) π : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [w_gen]
          rw [Real.coe_toNNReal _ (hpos i).le]
  have hint_prod : ∀ s j, Integrable (fun π ↦ (w_gen s π : ℝ) * π j) μ := fun s j ↦ by
    refine Integrable.of_bound ?_ (1 : ℝ) ?_
    · exact ((hm_w s).coe_nnreal_real.mul
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable).aestronglyMeasurable
    · filter_upwards [hae_unit, hL_ae_bounds s] with π hπ hLs
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |((w_gen s π : ℝ))| ≤ 1 := by
        dsimp only [w_gen]
        rw [Real.coe_toNNReal _ hLs.1.le, abs_of_nonneg hLs.1.le]
        exact hLs.2
      have h2 : |π j| ≤ 1 := by
        rw [abs_of_nonneg (hπ j).1.le]
        exact (hπ j).2
      simpa using mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
  refine ⟨hZ_tot_real_eq ▸ hZ_tot_real_pos, fun j ↦ ?_⟩
  rw [← hZ_tot_real_eq]
  change ∫ π, π j ∂μ.weighted wL = _
  rw [Measure.integral_weighted hm_wL.aemeasurable]
  simp only [NNReal.smul_def, smul_eq_mul]
  have hae_integrand : (fun π ↦ (wL π : ℝ) * π j) =ᵐ[μ]
      fun π ↦ ∑ i, β i * ((w_gen (idx i) π : ℝ) * π j) := by
    filter_upwards [hwL_real_ae] with π hπ
    rw [hπ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
  rw [integral_congr_ae hae_integrand,
    integral_finsetSum (Finset.univ : Finset κ)
      (f := fun i π ↦ β i * ((w_gen (idx i) π : ℝ) * π j))
      fun i _ ↦ (hint_prod (idx i) j).const_mul _]
  simp_rw [integral_const_mul, h_eval_int]
  change Z_tot.toReal⁻¹ * ∑ i, β i * ((Z (idx i)).toReal *
      ((nfPredictiveSimplex hn (hq (idx i))).weights j : ℝ)) = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Updating the uniform Dirichlet prior with any likelihood mixture `L ∈ likelihoodCredalSet n q`
produces a posterior whose predictive expectation distribution belongs to `predictiveCredalSet`. -/
theorem posteriorPredictive_mem_predictiveCredalSet_of_mem_likelihoodCredalSet
    {ι : Type*} [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : Y → ℝ} {q : ι → Y → ℝ} (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j)
    {L : EuclideanSpace ℝ Y → ℝ} (hL : L ∈ likelihoodCredalSet n q) :
    funToMeasure (fun j ↦ ∫ π, π j ∂(dirichletMeasure uniformDirichletPrior).weighted
      (fun π ↦ Real.toNNReal (L π))) ∈ predictiveCredalSet n q hn hq := by
  rw [likelihoodCredalSet_def, mem_convexHull_iff_exists_fintype] at hL
  obtain ⟨κ, _, β, g_fun, hβ0, hβ1, hg_range, hL_eq⟩ := hL
  choose idx hidx using fun i ↦ hg_range i
  have hL_eval : ∀ π, L π = ∑ i, β i * likelihoodFun (virtualCounts n (q (idx i))) π :=
    fun π ↦ by
      have h := congrFun hL_eq π
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [← h]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← hidx i]
  obtain ⟨hZ_tot_pos, hp_post_eq⟩ := posteriorPredictive_convexComb_eq hn hq hβ0 hβ1 idx hL_eval
  let Z_tot := ∑ i, β i * (likelihoodNormConst n q (idx i)).toReal
  let α : κ → ℝ := fun i ↦ β i * (likelihoodNormConst n q (idx i)).toReal / Z_tot
  have hα0 : ∀ i, 0 ≤ α i := fun i ↦
    div_nonneg (mul_nonneg (hβ0 i) (likelihoodNormConst_pos_ne_top hn hq (idx i)).2.2.le)
      hZ_tot_pos.le
  have hα1 : ∑ i, α i = 1 := by
    simp only [α, ← Finset.sum_div]
    exact div_self hZ_tot_pos.ne'
  let p_post : Y → ℝ := fun j ↦
    ∫ π, π j ∂(dirichletMeasure uniformDirichletPrior).weighted (fun π ↦ Real.toNNReal (L π))
  have hp0 : ∀ j, 0 ≤ p_post j := fun j ↦ by
    dsimp only [p_post]
    rw [hp_post_eq j]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα0 i) (NNReal.coe_nonneg _)
  have hp1 : ∑ j, p_post j = 1 := by
    dsimp only [p_post]
    simp_rw [hp_post_eq]
    rw [Finset.sum_comm]
    calc
      ∑ i, ∑ j, α i * ((nfPredictiveSimplex hn (hq (idx i))).weights j : ℝ)
        = ∑ i, α i * ∑ j, ((nfPredictiveSimplex hn (hq (idx i))).weights j : ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ i, α i * 1 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [StdSimplex.sum_coe_weights]
      _ = 1 := by simpa using hα1
  rw [predictiveCredalSet_def, mem_credalHull_iff_measureToFun (by
    rintro _ ⟨s, rfl⟩; dsimp only; rw [nfPredictiveMeasure_def]; infer_instance)]
  refine ⟨isProbabilityMeasure_funToMeasure hp0 hp1, ?_⟩
  rw [measureToFun_funToMeasure hp0, mem_convexHull_iff_exists_fintype]
  refine ⟨κ, inferInstance, α, fun i ↦ measureToFun (nfPredictiveMeasure hn (hq (idx i))),
    hα0, hα1, fun i ↦ ⟨nfPredictiveMeasure hn (hq (idx i)), ⟨idx i, rfl⟩, rfl⟩, ?_⟩
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, nfPredictiveMeasure_def,
    measureToFun_categoricalMeasure]
  exact (hp_post_eq j).symm

/-- Converse surjectivity: every predictive distribution `P ∈ predictiveCredalSet n q hn hq` arises
by updating the uniform Dirichlet prior with some likelihood mixture `L ∈ likelihoodCredalSet n q`.
-/
theorem exists_mem_likelihoodCredalSet_posteriorPredictive_eq
    {ι : Type*} [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : Y → ℝ} {q : ι → Y → ℝ} (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j)
    {P : Measure Y} (hP : P ∈ predictiveCredalSet n q hn hq) :
    ∃ L ∈ likelihoodCredalSet n q,
      funToMeasure (fun j ↦ ∫ π, π j ∂(dirichletMeasure uniformDirichletPrior).weighted
        (fun π ↦ Real.toNNReal (L π))) = P := by
  rw [predictiveCredalSet_def, mem_credalHull_iff_measureToFun (by
    rintro _ ⟨s, rfl⟩; dsimp only; rw [nfPredictiveMeasure_def]; infer_instance)] at hP
  obtain ⟨hP_prob, hP_hull⟩ := hP
  rw [mem_convexHull_iff_exists_fintype] at hP_hull
  obtain ⟨κ, _, α, g_fun, hα0, hα1, hg_range, hP_eq⟩ := hP_hull
  have h_ex : ∀ i, ∃ s : ι, measureToFun (nfPredictiveMeasure hn (hq s)) = g_fun i := fun i ↦ by
    obtain ⟨Q, ⟨s, rfl⟩, hQs⟩ := hg_range i
    exact ⟨s, hQs⟩
  choose idx hidx using h_ex
  let D : ℝ := ∑ i, α i / (likelihoodNormConst n q (idx i)).toReal
  have hD_pos : 0 < D := by
    have hex : ∃ i₀ : κ, 0 < α i₀ := by
      by_contra hno
      push Not at hno
      have h0 : ∑ i, α i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hno i) (hα0 i)
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    have hZ0 := (likelihoodNormConst_pos_ne_top hn hq (idx i₀)).2.2
    refine lt_of_lt_of_le (div_pos hi₀ hZ0) ?_
    exact Finset.single_le_sum (fun i _ ↦
      div_nonneg (hα0 i) (likelihoodNormConst_pos_ne_top hn hq (idx i)).2.2.le) (Finset.mem_univ i₀)
  let β : κ → ℝ := fun i ↦ (α i / (likelihoodNormConst n q (idx i)).toReal) / D
  have hβ0 : ∀ i, 0 ≤ β i := fun i ↦
    div_nonneg (div_nonneg (hα0 i) (likelihoodNormConst_pos_ne_top hn hq (idx i)).2.2.le)
      hD_pos.le
  have hβ1 : ∑ i, β i = 1 := by
    simp only [β, ← Finset.sum_div]
    exact div_self hD_pos.ne'
  let L : EuclideanSpace ℝ Y → ℝ :=
    fun π ↦ ∑ i, β i * likelihoodFun (virtualCounts n (q (idx i))) π
  have hL_mem : L ∈ likelihoodCredalSet n q := by
    rw [likelihoodCredalSet_def, mem_convexHull_iff_exists_fintype]
    refine ⟨κ, inferInstance, β, fun i ↦ likelihoodFun (virtualCounts n (q (idx i))),
      hβ0, hβ1, fun i ↦ ⟨idx i, rfl⟩, ?_⟩
    ext π
    simp [L]
  obtain ⟨_, hp_post_eq⟩ := posteriorPredictive_convexComb_eq hn hq hβ0 hβ1 idx fun _ ↦ rfl
  let Z_tot := ∑ i, β i * (likelihoodNormConst n q (idx i)).toReal
  have hZ_tot_eq : Z_tot = D⁻¹ := by
    dsimp only [Z_tot, β]
    calc
      ∑ i, (α i / (likelihoodNormConst n q (idx i)).toReal / D) *
          (likelihoodNormConst n q (idx i)).toReal
        = ∑ i, α i / D := Finset.sum_congr rfl fun i _ ↦ by
            have hZi : (likelihoodNormConst n q (idx i)).toReal ≠ 0 :=
              (likelihoodNormConst_pos_ne_top hn hq (idx i)).2.2.ne'
            field_simp [hZi]
      _ = (∑ i, α i) / D := (Finset.sum_div _ _ _).symm
      _ = D⁻¹ := by rw [hα1, one_div]
  refine ⟨L, hL_mem, ?_⟩
  have hp_eq_measure :
      (fun j ↦ ∫ π, π j ∂(dirichletMeasure uniformDirichletPrior).weighted
        (fun π ↦ Real.toNNReal (L π))) = measureToFun P := by
    ext j
    rw [hp_post_eq j]
    have hj := congrFun hP_eq j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    rw [← hj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hZi : (likelihoodNormConst n q (idx i)).toReal ≠ 0 :=
      (likelihoodNormConst_pos_ne_top hn hq (idx i)).2.2.ne'
    have hcoeff : β i * (likelihoodNormConst n q (idx i)).toReal / Z_tot = α i := by
      rw [hZ_tot_eq]
      dsimp only [β]
      field_simp [hZi, hD_pos.ne']
    rw [hcoeff, ← measureToFun_categoricalMeasure, ← nfPredictiveMeasure_def, hidx i]
  rw [hp_eq_measure, funToMeasure_measureToFun P]

/-- Exact characterization of `predictiveCredalSet`: `P` belongs to `predictiveCredalSet n q hn hq`
if and only if `P` is the Dirichlet posterior predictive expectation distribution for some
likelihood mixture `L ∈ likelihoodCredalSet n q`. -/
theorem mem_predictiveCredalSet_iff_exists_mem_likelihoodCredalSet
    {ι : Type*} [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : Y → ℝ} {q : ι → Y → ℝ} (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j)
    {P : Measure Y} :
    P ∈ predictiveCredalSet n q hn hq ↔
      ∃ L ∈ likelihoodCredalSet n q,
        funToMeasure (fun j ↦ ∫ π, π j ∂(dirichletMeasure uniformDirichletPrior).weighted
          (fun π ↦ Real.toNNReal (L π))) = P :=
  ⟨exists_mem_likelihoodCredalSet_posteriorPredictive_eq hn hq,
    fun ⟨_, hL, hEq⟩ ↦
      hEq ▸ posteriorPredictive_mem_predictiveCredalSet_of_mem_likelihoodCredalSet hn hq hL⟩

end LikelihoodAndPredictiveCredal

section CredalTopologyAndExtrema

/-- A set `𝓟` of measures on a finite discrete space `Y` is a credal set iff all its elements are
probability measures, its preimage in `ProbabilityMeasure Y` is closed under weak convergence,
and `measureToFun '' 𝓟` is convex. -/
theorem isCredalSet_iff_isClosed_preimage {Y : Type*} [Finite Y] [MeasurableSpace Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [OpensMeasurableSpace Y]
    [MeasurableSingletonClass Y] {𝓟 : Set (Measure Y)} :
    IsCredalSet 𝓟 ↔
      (∀ P ∈ 𝓟, IsProbabilityMeasure P) ∧
        IsClosed (ProbabilityMeasure.toMeasure ⁻¹' 𝓟) ∧
        Convex ℝ (measureToFun '' 𝓟) := by
  rw [isCredalSet_iff_measureToFun]
  constructor
  · rintro ⟨hprob, hclosed, hconv⟩
    exact ⟨hprob, (isClosed_preimage_probabilityMeasure_iff hprob).mpr hclosed, hconv⟩
  · rintro ⟨hprob, hclosed, hconv⟩
    exact ⟨hprob, (isClosed_preimage_probabilityMeasure_iff hprob).mp hclosed, hconv⟩

/-- Extreme elements of a set `𝓟` of probability measures on a finite space `Y` are precisely
those elements of `𝓟` that cannot be expressed as a nontrivial convex combination of two
distinct elements of `𝓟`. -/
theorem mem_extremeMeasures_iff_not_convexComb {Y : Type*} [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {𝓟 : Set (Measure Y)}
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {P : Measure Y} :
    P ∈ extremeMeasures 𝓟 ↔
      P ∈ 𝓟 ∧ ∀ Q₁ ∈ 𝓟, ∀ Q₂ ∈ 𝓟, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
        (∀ A : Set Y, P.real A = a * Q₁.real A + b * Q₂.real A) → Q₁ = P ∧ Q₂ = P := by
  classical
  let _ := Fintype.ofFinite Y
  rw [mem_extremeMeasures_iff_measureToFun hprob, mem_extremePoints]
  constructor
  · rintro ⟨hP, _, hex⟩
    refine ⟨hP, fun Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab hcomb ↦ ?_⟩
    have hseg : measureToFun P ∈ openSegment ℝ (measureToFun Q₁) (measureToFun Q₂) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, measureToFun_apply]
      exact (hcomb {j}).symm
    obtain ⟨h1, h2⟩ := hex (measureToFun Q₁) ⟨Q₁, hQ₁, rfl⟩ (measureToFun Q₂) ⟨Q₂, hQ₂, rfl⟩ hseg
    have _ := hprob P hP
    have _ := hprob Q₁ hQ₁
    have _ := hprob Q₂ hQ₂
    exact ⟨measureToFun_inj_of_isFiniteMeasure h1, measureToFun_inj_of_isFiniteMeasure h2⟩
  · rintro ⟨hP, hnot⟩
    refine ⟨hP, ⟨P, hP, rfl⟩, fun p₁ hp₁ p₂ hp₂ hseg ↦ ?_⟩
    obtain ⟨Q₁, hQ₁, rfl⟩ := hp₁
    obtain ⟨Q₂, hQ₂, rfl⟩ := hp₂
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
    have _ := hprob P hP
    have _ := hprob Q₁ hQ₁
    have _ := hprob Q₂ hQ₂
    have hset : ∀ A : Set Y, P.real A = a * Q₁.real A + b * Q₂.real A := fun A ↦ by
      let sA : Finset Y := A.toFinset
      have hA : (sA : Set Y) = A := Set.coe_toFinset A
      rw [← hA, measureReal_eq_sum_measureToFun, measureReal_eq_sum_measureToFun,
        measureReal_eq_sum_measureToFun, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := congrFun hcomb j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
      exact hj.symm
    obtain ⟨rfl, rfl⟩ := hnot Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab hset
    exact ⟨rfl, rfl⟩

end CredalTopologyAndExtrema

end CredalSets

end Papers.arxiv_2512_05526

end

