module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, Felix Christian Clemen, Jonathan
   A. Noel, "Maximizing Alternating Paths via Entropy", arXiv:2505.03903,
   https://arxiv.org/abs/2505.03903v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Base-2 Entropy, Conditional Independence, and Distribution Gluing

Base-2 discrete Shannon entropy, conditional entropy, uniform-maximum entropy, chain rules,
conditional independence, the deconditioning inequality, and the distribution gluing lemma for
finite discrete random variables.

## Main declarations

- `rvRange`, `condProb`, `condRange`, `entropy2`, `condEntropyGiven2`, `condEntropy2`.
- `entropy2_le_logb2_card_rvRange`, `entropy2_eq_logb2_card_rvRange_iff`,
  `entropy2_uniformFintype`.
- `entropy2_prod_eq_right`, `entropy2_prod_eq_left`, `condEntropy2_eq_sub`, `entropy2_pi_fin`,
  `entropy2_pi_fin_succ`.
- `CondIndep`, `condIndep_iff_mul_eq`, `condIndep_of_mul_eq`,
  `condIndep_iff_condMutualInfoRVReal_eq_zero`, `condEntropy2_prod_right_le`,
  `condEntropy2_prod_right_eq_iff`.
- `gluedPMF`, `gluedPMF_map_left`, `gluedPMF_map_right`, `condIndep_gluedPMF`, `exists_glued_rv`,
  `exists_glued_rv_same_space`.

## Source correspondence

In `SemiInducibility.tex` (`arXiv:2505.03903v1`,
`arXiv:2505.03903`, Section 3):
- `\label{defn:entropy}` and range/conditional definitions: `rvRange`, `condProb`, `condRange`,
  `entropy2`, `entropy2_eq_sum_logb2`, `condEntropyGiven2`, `condEntropy2`,
  `condEntropy2_eq_sum_logb2`.
- `\label{lem:unif}`: `entropy2_le_logb2_card_rvRange`, `entropy2_eq_logb2_card_rvRange_iff`,
  `entropy2_uniformFintype`.
- `\label{lem:chain}`: `entropy2_prod_eq_right`, `entropy2_prod_eq_left`, `condEntropy2_eq_sub`,
  `entropy2_pi_fin`, `entropy2_pi_fin_succ`.
- `\label{def:condIndep}`: `CondIndep`, `condIndep_iff_mul_eq`, `condIndep_of_mul_eq`,
  `condIndep_iff_condMutualInfoRVReal_eq_zero`.
- `\label{lem:condIndep}`: `condEntropy2_prod_right_le`, `condEntropy2_prod_right_eq_iff`.
- `\label{lem:glue}`: `gluedPMF`, `gluedPMF_map_left`, `gluedPMF_map_right`,
  `condIndep_gluedPMF`, `exists_glued_rv`, `exists_glued_rv_same_space`.

All results in this module are proved under standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2505_03903

section RangeAndCondProb

variable {Ω Ω₁ Ω₂ X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- The support range $\mathrm{rng}(U) = \{x \in X : \mathbb{P}(U = x) > 0\}$ of a finite
discrete random variable $U : \Omega \to X$. -/
def rvRange [Fintype X] (P : Measure Ω) (U : Ω → X) : Finset X := by
  classical exact Finset.univ.filter fun x ↦ 0 < P.real (U ⁻¹' {x})

/-- Definitional unfolding of `rvRange`. -/
lemma rvRange_def [Fintype X] (P : Measure Ω) (U : Ω → X) :
    rvRange P U = by classical exact Finset.univ.filter fun x ↦ 0 < P.real (U ⁻¹' {x}) :=
  rfl

/-- Membership characterization for `rvRange`. -/
@[simp, grind =]
theorem mem_rvRange_iff [Fintype X] {P : Measure Ω} {U : Ω → X} {x : X} :
    x ∈ rvRange P U ↔ 0 < P.real (U ⁻¹' {x}) := by
  classical simp [rvRange_def]

/-- Under a finite measure, `x ∈ rvRange P U` iff `P (U ⁻¹' {x}) ≠ 0`. -/
theorem mem_rvRange_iff_ne_zero [Fintype X] {P : Measure Ω} [IsFiniteMeasure P]
    {U : Ω → X} {x : X} : x ∈ rvRange P U ↔ P (U ⁻¹' {x}) ≠ 0 := by
  rw [mem_rvRange_iff, Measure.real]
  exact ⟨fun h h0 ↦ by simp [h0] at h,
    fun h ↦ ENNReal.toReal_pos h (measure_ne_top P _)⟩

/-- Under a finite measure and a.e.-measurability, `x ∈ rvRange P U` iff `P.map U {x} ≠ 0`. -/
theorem mem_rvRange_iff_map_ne_zero [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Measure Ω} [IsFiniteMeasure P] {U : Ω → X} (hU : AEMeasurable U P) {x : X} :
    x ∈ rvRange P U ↔ P.map U {x} ≠ 0 := by
  rw [mem_rvRange_iff_ne_zero, Measure.map_apply_of_aemeasurable hU (measurableSet_singleton x)]

/-- If `x ∉ rvRange P U`, then `P.real (U ⁻¹' {x}) = 0`. -/
theorem measureReal_eq_zero_of_notMem_rvRange [Fintype X] {P : Measure Ω} {U : Ω → X} {x : X}
    (hx : x ∉ rvRange P U) : P.real (U ⁻¹' {x}) = 0 := by
  rw [mem_rvRange_iff, not_lt] at hx
  exact le_antisymm hx measureReal_nonneg

/-- If `x ∉ rvRange P U` under a finite measure, then `P (U ⁻¹' {x}) = 0`. -/
theorem measure_eq_zero_of_notMem_rvRange [Fintype X] {P : Measure Ω} [IsFiniteMeasure P]
    {U : Ω → X} {x : X} (hx : x ∉ rvRange P U) : P (U ⁻¹' {x}) = 0 := by
  by_contra hne
  exact hx (mem_rvRange_iff_ne_zero.2 hne)

/-- If two random variables have the same pushforward measure, they have the same `rvRange`. -/
theorem rvRange_eq_of_map_eq [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {U₁ : Ω₁ → X} {U₂ : Ω₂ → X}
    (hU₁ : AEMeasurable U₁ P₁) (hU₂ : AEMeasurable U₂ P₂) (h : P₁.map U₁ = P₂.map U₂) :
    rvRange P₁ U₁ = rvRange P₂ U₂ := by
  ext x
  rw [mem_rvRange_iff, mem_rvRange_iff, Measure.real, Measure.real,
    ← Measure.map_apply_of_aemeasurable hU₁ (measurableSet_singleton x),
    ← Measure.map_apply_of_aemeasurable hU₂ (measurableSet_singleton x), h]

/-- Under a probability measure, `rvRange P U` is nonempty. -/
theorem rvRange_nonempty [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X} (hU : AEMeasurable U P) :
    (rvRange P U).Nonempty := by
  have _ : IsProbabilityMeasure (P.map U) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hU MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hzero : ∀ x : X, P.map U {x} = 0 := fun x ↦ by
    rw [Measure.map_apply_of_aemeasurable hU (measurableSet_singleton x)]
    exact measure_eq_zero_of_notMem_rvRange (by simp [hempty])
  have hsum : (P.map U) Set.univ = 0 := by
    rw [← Finset.coe_univ, ← sum_measure_singleton]
    exact Finset.sum_eq_zero fun x _ ↦ hzero x
  have h1 : (P.map U) Set.univ = 1 := measure_univ
  exact one_ne_zero (h1.symm.trans hsum)

/-- Under a probability measure, the singleton probabilities over `rvRange P U` sum to `1`. -/
theorem sum_rvRange_measureReal [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X} (hU : AEMeasurable U P) :
    ∑ x ∈ rvRange P U, P.real (U ⁻¹' {x}) = 1 := by
  have _ : IsProbabilityMeasure (P.map U) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hU MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hterm : ∀ x : X, P.real (U ⁻¹' {x}) = (P.map U).real {x} := fun x ↦ by
    rw [Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable hU (measurableSet_singleton x)]
  simp_rw [hterm]
  rw [Finset.sum_subset (Finset.subset_univ _)]
  · simp only [Measure.real]
    rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, sum_measure_singleton,
      Finset.coe_univ, measure_univ, ENNReal.toReal_one]
  · intro x _ hx
    rw [← hterm x]
    exact measureReal_eq_zero_of_notMem_rvRange hx

/-- Conditional probability $\mathbb{P}(U = x \mid V = y) = \mathbb{P}(U = x, V = y) /
\mathbb{P}(V = y)$, defaulting to `0` when $\mathbb{P}(V = y) = 0$. -/
def condProb (P : Measure Ω) (U : Ω → X) (V : Ω → Y) (x : X) (y : Y) : ℝ :=
  P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) / P.real (V ⁻¹' {y})

/-- Definitional unfolding of `condProb`. -/
lemma condProb_def (P : Measure Ω) (U : Ω → X) (V : Ω → Y) (x : X) (y : Y) :
    condProb P U V x y = P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) / P.real (V ⁻¹' {y}) := rfl

/-- Conditional probabilities are nonnegative. -/
theorem condProb_nonneg (P : Measure Ω) (U : Ω → X) (V : Ω → Y) (x : X) (y : Y) :
    0 ≤ condProb P U V x y :=
  div_nonneg measureReal_nonneg measureReal_nonneg

/-- Under a finite measure, conditional probabilities are at most `1`. -/
theorem condProb_le_one (P : Measure Ω) [IsFiniteMeasure P] (U : Ω → X) (V : Ω → Y)
    (x : X) (y : Y) : condProb P U V x y ≤ 1 := by
  rw [condProb_def]
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := P) (s := V ⁻¹' {y})) with hy0 | hypos
  · simp [← hy0]
  · exact (div_le_one hypos).2 (measureReal_mono Set.inter_subset_right)

/-- Outside `rvRange P V`, the conditional probability `condProb P U V x y` vanishes. -/
theorem condProb_eq_zero_of_notMem_rvRange [Fintype Y] {P : Measure Ω} {U : Ω → X} {V : Ω → Y}
    {x : X} {y : Y} (hy : y ∉ rvRange P V) : condProb P U V x y = 0 := by
  rw [condProb_def, measureReal_eq_zero_of_notMem_rvRange hy, div_zero]

/-- Multiplying `condProb P U V x y` by `P.real (V ⁻¹' {y})` recovers the joint probability
when `0 < P.real (V ⁻¹' {y})`. -/
theorem mul_condProb_eq {P : Measure Ω} {U : Ω → X} {V : Ω → Y} {x : X} {y : Y}
    (hy : 0 < P.real (V ⁻¹' {y})) :
    P.real (V ⁻¹' {y}) * condProb P U V x y = P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) := by
  rw [condProb_def, mul_div_cancel₀ _ hy.ne']

/-- Conditional probabilities depend only on the joint pushforward distribution. -/
theorem condProb_eq_of_map_eq [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {U₁ : Ω₁ → X} {V₁ : Ω₁ → Y} {U₂ : Ω₂ → X} {V₂ : Ω₂ → Y}
    (hU₁ : AEMeasurable U₁ P₁) (hV₁ : AEMeasurable V₁ P₁)
    (hU₂ : AEMeasurable U₂ P₂) (hV₂ : AEMeasurable V₂ P₂)
    (h : P₁.map (fun ω ↦ (U₁ ω, V₁ ω)) = P₂.map (fun ω ↦ (U₂ ω, V₂ ω)))
    (x : X) (y : Y) : condProb P₁ U₁ V₁ x y = condProb P₂ U₂ V₂ x y := by
  have hsnd : P₁.map V₁ = P₂.map V₂ := by
    rw [← Measure.snd_map_prodMk₀ hU₁ hV₁, ← Measure.snd_map_prodMk₀ hU₂ hV₂, h]
  have hnum : P₁.real (U₁ ⁻¹' {x} ∩ V₁ ⁻¹' {y}) = P₂.real (U₂ ⁻¹' {x} ∩ V₂ ⁻¹' {y}) := by
    rw [Measure.real, Measure.real,
      show U₁ ⁻¹' {x} ∩ V₁ ⁻¹' {y} = (fun ω ↦ (U₁ ω, V₁ ω)) ⁻¹' {(x, y)} by
        ext ω; simp [Prod.ext_iff],
      show U₂ ⁻¹' {x} ∩ V₂ ⁻¹' {y} = (fun ω ↦ (U₂ ω, V₂ ω)) ⁻¹' {(x, y)} by
        ext ω; simp [Prod.ext_iff],
      ← Measure.map_apply_of_aemeasurable (hU₁.prodMk hV₁) (measurableSet_singleton (x, y)),
      ← Measure.map_apply_of_aemeasurable (hU₂.prodMk hV₂) (measurableSet_singleton (x, y)), h]
  have hden : P₁.real (V₁ ⁻¹' {y}) = P₂.real (V₂ ⁻¹' {y}) := by
    rw [Measure.real, Measure.real,
      ← Measure.map_apply_of_aemeasurable hV₁ (measurableSet_singleton y),
      ← Measure.map_apply_of_aemeasurable hV₂ (measurableSet_singleton y), hsnd]
  rw [condProb_def, condProb_def, hnum, hden]

/-- Conditional support range $\mathrm{rng}(U \mid V = y) = \{x \in X :
\mathbb{P}(U = x \mid V = y) > 0\}$. -/
def condRange [Fintype X] (P : Measure Ω) (U : Ω → X) (V : Ω → Y) (y : Y) : Finset X := by
  classical exact Finset.univ.filter fun x ↦ 0 < condProb P U V x y

/-- Definitional unfolding of `condRange`. -/
lemma condRange_def [Fintype X] (P : Measure Ω) (U : Ω → X) (V : Ω → Y) (y : Y) :
    condRange P U V y =
      by classical exact Finset.univ.filter fun x ↦ 0 < condProb P U V x y := rfl

/-- Membership characterization for `condRange`. -/
@[simp, grind =]
theorem mem_condRange_iff [Fintype X] {P : Measure Ω} {U : Ω → X} {V : Ω → Y}
    {x : X} {y : Y} : x ∈ condRange P U V y ↔ 0 < condProb P U V x y := by
  classical simp [condRange_def]

/-- Under a finite measure, `x ∈ condRange P U V y` iff `0 < P.real (U ⁻¹' {x} ∩ V ⁻¹' {y})`. -/
theorem mem_condRange_iff_inter [Fintype X] {P : Measure Ω} [IsFiniteMeasure P]
    {U : Ω → X} {V : Ω → Y} {x : X} {y : Y} :
    x ∈ condRange P U V y ↔ 0 < P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) := by
  rw [mem_condRange_iff, condProb_def, div_pos_iff]
  refine ⟨fun h ↦ ?_,
    fun h ↦ Or.inl ⟨h, lt_of_lt_of_le h (measureReal_mono Set.inter_subset_right)⟩⟩
  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact h1
  · linarith [measureReal_nonneg (μ := P) (s := V ⁻¹' {y})]

/-- Outside `condRange P U V y`, `condProb P U V x y` vanishes. -/
theorem condProb_eq_zero_of_notMem_condRange [Fintype X] {P : Measure Ω} {U : Ω → X}
    {V : Ω → Y} {x : X} {y : Y} (hx : x ∉ condRange P U V y) : condProb P U V x y = 0 := by
  rw [mem_condRange_iff, not_lt] at hx
  exact le_antisymm hx (condProb_nonneg P U V x y)

/-- For `y ∈ rvRange P V`, the conditional probabilities over `condRange P U V y` sum to `1`. -/
theorem sum_condProb_eq_one [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure Ω} [IsFiniteMeasure P] {U : Ω → X} {V : Ω → Y}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) {y : Y} (hy : y ∈ rvRange P V) :
    ∑ x ∈ condRange P U V y, condProb P U V x y = 1 := by
  have hypos : 0 < P.real (V ⁻¹' {y}) := mem_rvRange_iff.1 hy
  rw [Finset.sum_subset (Finset.subset_univ _)]
  · simp_rw [condProb_def, ← Finset.sum_div]
    rw [div_eq_one_iff_eq hypos.ne']
    have hsum : ∑ x : X, P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) = P.real (V ⁻¹' {y}) := by
      let ρ := P.map (fun ω ↦ (U ω, V ω))
      have hsnd : ρ.snd = P.map V := Measure.snd_map_prodMk₀ hU hV
      have hLHS : ∀ x : X, P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) = ρ.real {(x, y)} := fun x ↦ by
        rw [Measure.real, Measure.real,
          Measure.map_apply_of_aemeasurable (hU.prodMk hV) (measurableSet_singleton (x, y)),
          show (fun ω ↦ (U ω, V ω)) ⁻¹' {(x, y)} = U ⁻¹' {x} ∩ V ⁻¹' {y} by
            ext ω; simp [Prod.ext_iff]]
      have hRHS : P.real (V ⁻¹' {y}) = ρ.snd.real {y} := by
        rw [hsnd, Measure.real, Measure.real,
          Measure.map_apply_of_aemeasurable hV (measurableSet_singleton y)]
      simp_rw [hLHS]
      rw [hRHS, Measure.real, Measure.snd_apply (measurableSet_singleton y),
        show Prod.snd ⁻¹' ({y} : Set Y) =
            ((Finset.univ ×ˢ ({y} : Finset Y) : Finset (X × Y)) : Set (X × Y)) by
          ext ⟨a, b⟩; simp [eq_comm],
        ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
        Finset.sum_product_right, Finset.sum_singleton]
      rfl
    exact hsum
  · intro x _ hx
    exact condProb_eq_zero_of_notMem_condRange hx

/-- For `y ∈ rvRange P V`, `condRange P U V y` is nonempty. -/
theorem condRange_nonempty [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure Ω} [IsFiniteMeasure P] {U : Ω → X} {V : Ω → Y}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) {y : Y} (hy : y ∈ rvRange P V) :
    (condRange P U V y).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have h := sum_condProb_eq_one hU hV hy
  simp [hempty] at h

end RangeAndCondProb

section EntropyAndCondEntropy

variable {Ω Ω₁ Ω₂ X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- Base-2 discrete Shannon entropy $\mathbb{H}(U) = H_{P,\mathbb{R}}(U) / \log 2$ of a random
variable $U : \Omega \to X$ into a finite measurable space $X$. -/
def entropy2 [Fintype X] [MeasurableSpace X]
    (P : Measure Ω) (U : Ω → X) : ℝ :=
  InformationTheory.shannonEntropyRVReal U P / Real.log 2

/-- Definitional unfolding of `entropy2`. -/
lemma entropy2_def [Fintype X] [MeasurableSpace X]
    (P : Measure Ω) (U : Ω → X) :
    entropy2 P U = InformationTheory.shannonEntropyRVReal U P / Real.log 2 := rfl

/-- Base-2 Shannon entropy of a constant random variable under a probability measure vanishes. -/
@[simp]
theorem entropy2_const [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (c : X) (P : Measure Ω) [IsProbabilityMeasure P] :
    entropy2 P (fun _ : Ω ↦ c) = 0 := by
  rw [entropy2_def, shannonEntropyRVReal_const, zero_div]

/-- Base-2 Shannon entropy under a probability measure is nonnegative. -/
theorem entropy2_nonneg [Fintype X] [MeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → X) :
    0 ≤ entropy2 P U :=
  div_nonneg (shannonEntropyReal_nonneg _) (Real.log_pos (by norm_num)).le

/-- Expansion of `entropy2` as $-\sum_{x \in \mathrm{rng}(U)} \mathbb{P}(U = x)
\log_2(\mathbb{P}(U = x))$. -/
theorem entropy2_eq_sum_logb2 [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Measure Ω} {U : Ω → X} (hU : AEMeasurable U P) :
    entropy2 P U = - ∑ x ∈ rvRange P U, P.real (U ⁻¹' {x}) * Real.logb 2 (P.real (U ⁻¹' {x})) := by
  rw [entropy2_def, shannonEntropyRVReal_def, shannonEntropyReal_def, Finset.sum_div,
    ← Finset.sum_neg_distrib]
  have hterm : ∀ x : X,
      Real.negMulLog ((P.map U).real {x}) / Real.log 2 =
        -(P.real (U ⁻¹' {x}) * Real.logb 2 (P.real (U ⁻¹' {x}))) := fun x ↦ by
    have hm : (P.map U).real {x} = P.real (U ⁻¹' {x}) := by
      rw [Measure.real, Measure.real,
        Measure.map_apply_of_aemeasurable hU (measurableSet_singleton x)]
    rw [hm, Real.negMulLog, ← Real.log_div_log]
    ring
  simp_rw [hterm]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
  simp [measureReal_eq_zero_of_notMem_rvRange hx]

/-- Base-2 entropy is invariant under measurable equivalences of the target space. -/
theorem entropy2_comp_equiv [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (e : X ≃ᵐ Y)
    {P : Measure Ω} {U : Ω → X} (hU : AEMeasurable U P) :
    entropy2 P (e ∘ U) = entropy2 P U := by
  rw [entropy2_def, entropy2_def, shannonEntropyRVReal_comp_equiv e hU]

/-- Equal pushforward distributions yield equal base-2 Shannon entropies. -/
theorem entropy2_eq_of_map_eq [Fintype X] [MeasurableSpace X]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {U₁ : Ω₁ → X} {U₂ : Ω₂ → X}
    (h : P₁.map U₁ = P₂.map U₂) :
    entropy2 P₁ U₁ = entropy2 P₂ U₂ := by
  rw [entropy2_def, entropy2_def, shannonEntropyRVReal_def, shannonEntropyRVReal_def, h]

/-- Base-2 entropy of the identity random variable under `p.toMeasure` equals
`pmfShannonEntropyReal p / Real.log 2`. -/
theorem entropy2_toMeasure_pmf [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PMF X) :
    entropy2 p.toMeasure id = InformationTheory.pmfShannonEntropyReal p / Real.log 2 := by
  rw [entropy2_def, shannonEntropyRVReal_def, Measure.map_id, shannonEntropyReal_toMeasure]

/-- Pointwise base-2 conditional entropy $\mathbb{H}(U \mid V = y) =
-\sum_{x \in \mathrm{rng}(U \mid V = y)} \mathbb{P}(U = x \mid V = y)
\log_2(\mathbb{P}(U = x \mid V = y))$. -/
def condEntropyGiven2 [Fintype X] (P : Measure Ω) (U : Ω → X) (V : Ω → Y) (y : Y) : ℝ :=
  - ∑ x ∈ condRange P U V y, condProb P U V x y * Real.logb 2 (condProb P U V x y)

/-- Definitional unfolding of `condEntropyGiven2`. -/
lemma condEntropyGiven2_def [Fintype X] (P : Measure Ω) (U : Ω → X) (V : Ω → Y) (y : Y) :
    condEntropyGiven2 P U V y =
      - ∑ x ∈ condRange P U V y, condProb P U V x y * Real.logb 2 (condProb P U V x y) := rfl

/-- Pointwise base-2 conditional entropy is nonnegative under a finite measure. -/
theorem condEntropyGiven2_nonneg [Fintype X] (P : Measure Ω) [IsFiniteMeasure P]
    (U : Ω → X) (V : Ω → Y) (y : Y) : 0 ≤ condEntropyGiven2 P U V y := by
  rw [condEntropyGiven2_def, neg_nonneg]
  refine Finset.sum_nonpos fun x _ ↦ ?_
  have h0 : 0 ≤ condProb P U V x y := condProb_nonneg P U V x y
  have h1 : condProb P U V x y ≤ 1 := condProb_le_one P U V x y
  have hlog : Real.logb 2 (condProb P U V x y) ≤ 0 :=
    (Real.logb_nonpos_iff' (by norm_num) h0).2 h1
  exact mul_nonpos_of_nonneg_of_nonpos h0 hlog

/-- Base-2 conditional Shannon entropy $\mathbb{H}(U \mid V) = H_{P,\mathbb{R}}(U \mid V) /
\log 2$. -/
def condEntropy2 [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure Ω) (U : Ω → X) (V : Ω → Y) : ℝ :=
  InformationTheory.condEntropyRVReal U V P / Real.log 2

/-- Definitional unfolding of `condEntropy2`. -/
lemma condEntropy2_def [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure Ω) (U : Ω → X) (V : Ω → Y) :
    condEntropy2 P U V = InformationTheory.condEntropyRVReal U V P / Real.log 2 := rfl

/-- Base-2 conditional entropy under a probability measure is nonnegative. -/
theorem condEntropy2_nonneg [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → X) (V : Ω → Y) :
    0 ≤ condEntropy2 P U V :=
  div_nonneg (condEntropyRVReal_nonneg U V P) (Real.log_pos (by norm_num)).le

/-- Equal joint pushforward distributions yield equal base-2 conditional entropies. -/
theorem condEntropy2_eq_of_map_eq [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSpace Y]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {U₁ : Ω₁ → X} {V₁ : Ω₁ → Y}
    {U₂ : Ω₂ → X} {V₂ : Ω₂ → Y}
    (h : P₁.map (fun ω ↦ (U₁ ω, V₁ ω)) = P₂.map (fun ω ↦ (U₂ ω, V₂ ω))) :
    condEntropy2 P₁ U₁ V₁ = condEntropy2 P₂ U₂ V₂ := by
  rw [condEntropy2_def, condEntropy2_def, condEntropyRVReal_def, condEntropyRVReal_def, h]

/-- Base-2 conditional entropy equals $\sum_{y \in \mathrm{rng}(V)} \mathbb{P}(V = y)\,
\mathbb{H}(U \mid V = y)$. -/
theorem condEntropy2_eq_sum_logb2 [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure Ω} [IsFiniteMeasure P] {U : Ω → X} {V : Ω → Y}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropy2 P U V =
      ∑ y ∈ rvRange P V, P.real (V ⁻¹' {y}) * condEntropyGiven2 P U V y := by
  rw [condEntropy2_def, condEntropyRVReal_def, condEntropyReal_def, Finset.sum_div]
  set ρ := P.map (fun ω ↦ (U ω, V ω))
  have hsnd : ρ.snd = P.map V := Measure.snd_map_prodMk₀ hU hV
  have hV_eq : ∀ y : Y, ρ.snd.real {y} = P.real (V ⁻¹' {y}) := fun y ↦ by
    rw [hsnd, Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable hV (measurableSet_singleton y)]
  have hUV_eq : ∀ (x : X) (y : Y), ρ.real {(x, y)} = P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) := fun x y ↦ by
    rw [Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable (hU.prodMk hV) (measurableSet_singleton (x, y)),
      show (fun ω ↦ (U ω, V ω)) ⁻¹' {(x, y)} = U ⁻¹' {x} ∩ V ⁻¹' {y} by
        ext ω; simp [Prod.ext_iff]]
  simp_rw [hV_eq, hUV_eq]
  rw [← Finset.sum_subset (Finset.subset_univ (rvRange P V)) fun y _ hy ↦ by
    rw [Finset.sum_div]
    exact Finset.sum_eq_zero fun x _ ↦ by
      have h0 : P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) = 0 := le_antisymm
        ((measureReal_mono Set.inter_subset_right).trans_eq
          (measureReal_eq_zero_of_notMem_rvRange hy))
        measureReal_nonneg
      simp [h0]]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hypos : 0 < P.real (V ⁻¹' {y}) := mem_rvRange_iff.1 hy
  rw [condEntropyGiven2_def, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_div]
  symm
  refine (Finset.sum_subset (Finset.subset_univ (condRange P U V y)) fun x _ hx ↦ ?_).trans
    (Finset.sum_congr rfl fun x _ ↦ ?_)
  · have hcp0 : condProb P U V x y = 0 := condProb_eq_zero_of_notMem_condRange hx
    rw [hcp0, zero_mul, neg_zero, mul_zero]
  · by_cases hx : x ∈ condRange P U V y
    · have hpos : 0 < P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) := mem_condRange_iff_inter.1 hx
      rw [condProb_def, ← Real.log_div_log, Real.log_div hpos.ne' hypos.ne',
        Real.log_div hypos.ne' hpos.ne']
      field_simp [hypos.ne']
      ring
    · have hcp0 : condProb P U V x y = 0 := condProb_eq_zero_of_notMem_condRange hx
      have hnum0 : P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) = 0 := by
        have h := mul_condProb_eq hypos (U := U) (x := x)
        rw [hcp0, mul_zero] at h
        exact h.symm
      rw [hcp0, hnum0, zero_mul, neg_zero, mul_zero, zero_mul, zero_div]

/-- Expanded double-sum formula for `condEntropy2` in base-2 logarithms. -/
theorem condEntropy2_eq_double_sum_logb2 [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure Ω} [IsFiniteMeasure P] {U : Ω → X} {V : Ω → Y}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropy2 P U V = ∑ y ∈ rvRange P V, P.real (V ⁻¹' {y}) *
      (- ∑ x ∈ condRange P U V y, condProb P U V x y * Real.logb 2 (condProb P U V x y)) :=
  condEntropy2_eq_sum_logb2 hU hV

/-- Conditional base-2 entropy is invariant under measurable equivalences on the first
variable. -/
theorem condEntropy2_comp_equiv_left {X' : Type*} [Fintype X] [Fintype X'] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace X']
    [MeasurableSingletonClass X'] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (e : X ≃ᵐ X') {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropy2 P (e ∘ U) V = condEntropy2 P U V := by
  rw [condEntropy2_def, condEntropy2_def, condEntropyRVReal_comp_equiv_left e hU hV]

/-- Conditional base-2 entropy is invariant under measurable equivalences on the second
variable. -/
theorem condEntropy2_comp_equiv_right {Y' : Type*} [Fintype X] [Fintype Y] [Fintype Y']
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSpace Y'] [MeasurableSingletonClass Y']
    (e : Y ≃ᵐ Y') {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropy2 P U (e ∘ V) = condEntropy2 P U V := by
  rw [condEntropy2_def, condEntropy2_def, condEntropyRVReal_comp_equiv_right e hU hV]

/-- Conditional base-2 entropy of a constant random variable given `V` vanishes. -/
@[simp]
theorem condEntropy2_const_left [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (c : X) {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P] (hV : AEMeasurable V P) :
    condEntropy2 P (fun _ : Ω ↦ c) V = 0 := by
  rw [condEntropy2_def, condEntropyRVReal_const_left c hV, zero_div]

/-- Conditioning `U` on a constant leaves its base-2 entropy unchanged. -/
@[simp]
theorem condEntropy2_const_right [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} (c : Y) {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) :
    condEntropy2 P U (fun _ : Ω ↦ c) = entropy2 P U := by
  rw [condEntropy2_def, entropy2_def, condEntropyRVReal_const_right c hU]

/-- A deterministic measurable function of `V` has zero conditional base-2 entropy given `V`. -/
@[simp]
theorem condEntropy2_comp_self [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {g : Y → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hg : Measurable g) (hV : AEMeasurable V P) :
    condEntropy2 P (g ∘ V) V = 0 := by
  rw [condEntropy2_def, condEntropyRVReal_comp_self hg hV, zero_div]

/-- Conditioning reduces base-2 Shannon entropy: `condEntropy2 P U V ≤ entropy2 P U`. -/
theorem condEntropy2_le_entropy2 [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropy2 P U V ≤ entropy2 P U :=
  div_le_div_of_nonneg_right (condEntropyRVReal_le_shannonEntropyRVReal hU hV)
    (Real.log_pos (by norm_num)).le

/-- `condEntropy2 P U V = entropy2 P U` if and only if `U` and `V` are independent. -/
theorem condEntropy2_eq_entropy2_iff [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropy2 P U V = entropy2 P U ↔ U ⟂ᵢ[P] V := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [condEntropy2_def, entropy2_def, div_left_inj₀ hlog,
    condEntropyRVReal_eq_shannonEntropyRVReal_iff hU hV]

/-- Conditional data-processing inequality in base 2. -/
theorem condEntropy2_comp_le_right [Fintype X] [Fintype Y] [Fintype Z] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {h : Y → Z} (hh : Measurable h) :
    condEntropy2 P U V ≤ condEntropy2 P U (h ∘ V) :=
  div_le_div_of_nonneg_right (condEntropyRVReal_le_comp_right hU hV hh)
    (Real.log_pos (by norm_num)).le

/-- Conditional chain rule in base 2 for a pair conditioned on `W`. -/
theorem condEntropy2_prod_left [Fintype X] [Fintype Y] [Fintype Z] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    condEntropy2 P (fun ω ↦ (U ω, V ω)) W =
      condEntropy2 P V W + condEntropy2 P U (fun ω ↦ (V ω, W ω)) := by
  rw [condEntropy2_def, condEntropy2_def, condEntropy2_def, condEntropyRVReal_prod_left hU hV hW,
    add_div]

end EntropyAndCondEntropy

section UniformMaxAndChainRule

variable {Ω X Y : Type*} [MeasurableSpace Ω]

/-- **Maximality of the uniform distribution**: for any random variable $U : \Omega \to X$ on a
probability space into a finite measurable singleton space, $\mathbb{H}(U) \le
\log_2(|\mathrm{rng}(U)|)$. -/
theorem entropy2_le_logb2_card_rvRange [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X} (hU : AEMeasurable U P) :
    entropy2 P U ≤ Real.logb 2 (rvRange P U).card := by
  let R := rvRange P U
  have _ : IsProbabilityMeasure (P.map U) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hU MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  obtain ⟨x₀, hx₀⟩ := rvRange_nonempty hU
  have _ : Nonempty {x : X // x ∈ R} := ⟨⟨x₀, hx₀⟩⟩
  have hsum : ∑ z : {x : X // x ∈ R}, P.map U {z.1} = 1 := by
    rw [Finset.sum_coe_sort R (fun x ↦ P.map U {x}),
      Finset.sum_subset (Finset.subset_univ R),
      sum_measure_singleton, Finset.coe_univ, measure_univ]
    intro x _ hx
    rw [Measure.map_apply_of_aemeasurable hU (measurableSet_singleton x)]
    exact measure_eq_zero_of_notMem_rvRange hx
  let q : PMF {x : X // x ∈ R} := PMF.ofFintype (fun z ↦ P.map U {z.1}) hsum
  have hq_real : ∀ z : {x : X // x ∈ R}, (q z).toReal = (P.map U).real {z.1} := fun _ ↦ rfl
  have hEq : InformationTheory.shannonEntropyRVReal U P =
      InformationTheory.pmfShannonEntropyReal q := by
    rw [shannonEntropyRVReal_def, shannonEntropyReal_def, pmfShannonEntropyReal_def]
    simp_rw [hq_real]
    rw [Finset.sum_coe_sort R (fun x ↦ Real.negMulLog ((P.map U).real {x}))]
    symm
    refine Finset.sum_subset (Finset.subset_univ R) fun x _ hx ↦ ?_
    have h0 : P.real (U ⁻¹' {x}) = 0 := measureReal_eq_zero_of_notMem_rvRange hx
    rw [Measure.real, Measure.map_apply_of_aemeasurable hU (measurableSet_singleton x),
      ← Measure.real, h0, Real.negMulLog_zero]
  rw [entropy2_def, hEq, Real.logb,
    show (R.card : ℝ) = (Fintype.card {x : X // x ∈ R} : ℝ) by rw [Fintype.card_coe]]
  exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card q)
    (Real.log_pos (by norm_num)).le

/-- **Uniformity equality criterion**: $\mathbb{H}(U) = \log_2(|\mathrm{rng}(U)|)$ if and only
if $\mathbb{P}(U = x) = |\mathrm{rng}(U)|^{-1}$ for every $x \in \mathrm{rng}(U)$. -/
theorem entropy2_eq_logb2_card_rvRange_iff [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X}
    (hU : AEMeasurable U P) :
    entropy2 P U = Real.logb 2 (rvRange P U).card ↔
      ∀ x ∈ rvRange P U, P.real (U ⁻¹' {x}) = 1 / ((rvRange P U).card : ℝ) := by
  let R := rvRange P U
  have _ : IsProbabilityMeasure (P.map U) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hU MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  obtain ⟨x₀, hx₀⟩ := rvRange_nonempty hU
  have _ : Nonempty {x : X // x ∈ R} := ⟨⟨x₀, hx₀⟩⟩
  have hsum : ∑ z : {x : X // x ∈ R}, P.map U {z.1} = 1 := by
    rw [Finset.sum_coe_sort R (fun x ↦ P.map U {x}),
      Finset.sum_subset (Finset.subset_univ R),
      sum_measure_singleton, Finset.coe_univ, measure_univ]
    intro x _ hx
    rw [Measure.map_apply_of_aemeasurable hU (measurableSet_singleton x)]
    exact measure_eq_zero_of_notMem_rvRange hx
  let q : PMF {x : X // x ∈ R} := PMF.ofFintype (fun z ↦ P.map U {z.1}) hsum
  have hq_real : ∀ z : {x : X // x ∈ R}, (q z).toReal = (P.map U).real {z.1} := fun _ ↦ rfl
  have hEq : InformationTheory.shannonEntropyRVReal U P =
      InformationTheory.pmfShannonEntropyReal q := by
    rw [shannonEntropyRVReal_def, shannonEntropyReal_def, pmfShannonEntropyReal_def]
    simp_rw [hq_real]
    rw [Finset.sum_coe_sort R (fun x ↦ Real.negMulLog ((P.map U).real {x}))]
    symm
    refine Finset.sum_subset (Finset.subset_univ R) fun x _ hx ↦ ?_
    have h0 : P.real (U ⁻¹' {x}) = 0 := measureReal_eq_zero_of_notMem_rvRange hx
    rw [Measure.real, Measure.map_apply_of_aemeasurable hU (measurableSet_singleton x),
      ← Measure.real, h0, Real.negMulLog_zero]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard_ne : (R.card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨x₀, hx₀⟩)
  rw [entropy2_def, hEq, Real.logb, div_left_inj₀ hlog.ne',
    show (R.card : ℝ) = (Fintype.card {x : X // x ∈ R} : ℝ) by rw [Fintype.card_coe],
    pmfShannonEntropyReal_eq_log_card_iff q, PMF.ext_iff, Subtype.forall]
  refine forall₂_congr fun x hx ↦ ?_
  rw [PMF.ofFintype_apply, PMF.uniformFintype_apply, Fintype.card_coe,
    ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.inv_ne_top.mpr hcard_ne),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div,
    Measure.map_apply_of_aemeasurable hU (measurableSet_singleton x), Measure.real]

/-- Base-2 entropy of the uniform distribution on a finite nonempty measurable singleton type
equals $\log_2 |\alpha|$. -/
theorem entropy2_uniformFintype {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    entropy2 (PMF.uniformFintype α).toMeasure id = Real.logb 2 (Fintype.card α) := by
  rw [entropy2_toMeasure_pmf, (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl, Real.logb]

/-- **Binary chain rule** conditioning on the second variable:
$\mathbb{H}(U, V) = \mathbb{H}(V) + \mathbb{H}(U \mid V)$. -/
theorem entropy2_prod_eq_right [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure Ω} [IsFiniteMeasure P] {U : Ω → X} {V : Ω → Y}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    entropy2 P (fun ω ↦ (U ω, V ω)) = entropy2 P V + condEntropy2 P U V := by
  rw [entropy2_def, entropy2_def, condEntropy2_def,
    shannonEntropyRVReal_prod_eq_right hU hV, add_div]

/-- **Binary chain rule** conditioning on the first variable:
$\mathbb{H}(U, V) = \mathbb{H}(U) + \mathbb{H}(V \mid U)$. -/
theorem entropy2_prod_eq_left [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure Ω} [IsFiniteMeasure P] {U : Ω → X} {V : Ω → Y}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    entropy2 P (fun ω ↦ (U ω, V ω)) = entropy2 P U + condEntropy2 P V U := by
  rw [entropy2_def, entropy2_def, condEntropy2_def,
    shannonEntropyRVReal_prod_eq_left hU hV, add_div]

/-- Difference identity for base-2 conditional entropy:
$\mathbb{H}(U \mid V) = \mathbb{H}(U, V) - \mathbb{H}(V)$. -/
theorem condEntropy2_eq_sub [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure Ω} [IsFiniteMeasure P] {U : Ω → X} {V : Ω → Y}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropy2 P U V = entropy2 P (fun ω ↦ (U ω, V ω)) - entropy2 P V := by
  linarith [entropy2_prod_eq_right hU hV]

/-- **$n$-variable chain rule** for base-2 discrete Shannon entropy. -/
theorem entropy2_pi_fin {n : ℕ} {α : Fin n → Type*} [∀ k, Fintype (α k)]
    [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ∀ k : Fin n, Ω → α k} (hU : ∀ k, AEMeasurable (U k) P) :
    entropy2 P (fun ω (k : Fin n) ↦ U k ω) = ∑ k : Fin n,
      condEntropy2 P (U k) (fun ω (j : Fin k.val) ↦ U ⟨j.val, j.isLt.trans k.isLt⟩ ω) := by
  rw [entropy2_def, shannonEntropyRVReal_pi_fin hU, Finset.sum_div]
  rfl

/-- **$(n+1)$-variable chain rule** separating the initial term $\mathbb{H}(U_0)$ from the
remaining conditional terms $\sum_{i=1}^n \mathbb{H}(U_i \mid U_0, \dots, U_{i-1})$. -/
theorem entropy2_pi_fin_succ {n : ℕ} {α : Fin (n + 1) → Type*} [∀ k, Fintype (α k)]
    [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ∀ k : Fin (n + 1), Ω → α k}
    (hU : ∀ k, AEMeasurable (U k) P) :
    entropy2 P (fun ω (k : Fin (n + 1)) ↦ U k ω) = entropy2 P (U 0) + ∑ i : Fin n,
      condEntropy2 P (U i.succ)
        (fun ω (j : Fin i.succ.val) ↦ U ⟨j.val, j.isLt.trans i.succ.isLt⟩ ω) := by
  rw [entropy2_pi_fin hU, Fin.sum_univ_succ]
  congr 1
  let f0 : ∀ j : Fin (0 : Fin (n + 1)).val,
      α ⟨j.val, j.isLt.trans (0 : Fin (n + 1)).isLt⟩ := fun j ↦ Fin.elim0 j
  have hconst : (fun ω (j : Fin (0 : Fin (n + 1)).val) ↦
      U ⟨j.val, j.isLt.trans (0 : Fin (n + 1)).isLt⟩ ω) = fun _ ↦ f0 := by
    funext ω j
    exact Fin.elim0 j
  rw [hconst, condEntropy2_const_right f0 (hU 0)]

end UniformMaxAndChainRule

section CondIndepAndDeconditioning

variable {Ω X Y Z : Type*} [MeasurableSpace Ω]

/-- Conditional independence of $U$ and $V$ given $W$: for all $y \in \mathrm{rng}(W)$,
$x \in \mathrm{rng}(U \mid W = y)$, and $z \in \mathrm{rng}(V \mid W = y)$, one has
$\mathbb{P}(U = x \mid W = y, V = z) = \mathbb{P}(U = x \mid W = y)$ and
$\mathbb{P}(V = z \mid W = y, U = x) = \mathbb{P}(V = z \mid W = y)$. -/
def CondIndep [Fintype X] [Fintype Z] [Fintype Y]
    (P : Measure Ω) (U : Ω → X) (V : Ω → Z) (W : Ω → Y) : Prop :=
  ∀ y ∈ rvRange P W, ∀ x ∈ condRange P U W y, ∀ z ∈ condRange P V W y,
    condProb P U (fun ω ↦ (W ω, V ω)) x (y, z) = condProb P U W x y ∧
      condProb P V (fun ω ↦ (W ω, U ω)) z (y, x) = condProb P V W z y

/-- Definitional unfolding of `CondIndep`. -/
lemma condIndep_def [Fintype X] [Fintype Z] [Fintype Y]
    (P : Measure Ω) (U : Ω → X) (V : Ω → Z) (W : Ω → Y) :
    CondIndep P U V W ↔
      ∀ y ∈ rvRange P W, ∀ x ∈ condRange P U W y, ∀ z ∈ condRange P V W y,
        condProb P U (fun ω ↦ (W ω, V ω)) x (y, z) = condProb P U W x y ∧
          condProb P V (fun ω ↦ (W ω, U ω)) z (y, x) = condProb P V W z y :=
  Iff.rfl

/-- Conditional independence is symmetric in the first two variables. -/
theorem condIndep_symm [Fintype X] [Fintype Z] [Fintype Y]
    {P : Measure Ω} {U : Ω → X} {V : Ω → Z} {W : Ω → Y}
    (h : CondIndep P U V W) : CondIndep P V U W := by
  intro y hy z hz x hx
  exact (h y hy x hx z hz).symm

omit [MeasurableSpace Ω] in
private lemma preimage_inter_prod_pair {α β γ : Type*} (f : Ω → α) (g : Ω → β) (k : Ω → γ)
    (a : α) (b : β) (c : γ) :
    f ⁻¹' {a} ∩ (fun ω ↦ (k ω, g ω)) ⁻¹' {(c, b)} = f ⁻¹' {a} ∩ (g ⁻¹' {b} ∩ k ⁻¹' {c}) := by
  ext ω; simp [Prod.ext_iff]; tauto

omit [MeasurableSpace Ω] in
private lemma preimage_prod_pair {α β : Type*} (f : Ω → α) (g : Ω → β) (a : α) (b : β) :
    (fun ω ↦ (f ω, g ω)) ⁻¹' {(a, b)} = g ⁻¹' {b} ∩ f ⁻¹' {a} := by
  ext ω; simp [Prod.ext_iff, and_comm]

/-- Product factorization criterion characterizing `CondIndep` under any finite measure. -/
theorem condIndep_iff_mul_eq [Fintype X] [Fintype Z] [Fintype Y]
    {P : Measure Ω} [IsFiniteMeasure P] {U : Ω → X} {V : Ω → Z} {W : Ω → Y} :
    CondIndep P U V W ↔ ∀ (x : X) (z : Z) (y : Y),
      P.real (U ⁻¹' {x} ∩ (V ⁻¹' {z} ∩ W ⁻¹' {y})) * P.real (W ⁻¹' {y}) =
        P.real (U ⁻¹' {x} ∩ W ⁻¹' {y}) * P.real (V ⁻¹' {z} ∩ W ⁻¹' {y}) := by
  refine ⟨fun h x z y ↦ ?_, fun h y hy x hx z hz ↦ ?_⟩
  · by_cases hy : y ∈ rvRange P W
    · by_cases hx : x ∈ condRange P U W y
      · by_cases hz : z ∈ condRange P V W y
        · have hypos : 0 < P.real (W ⁻¹' {y}) := mem_rvRange_iff.1 hy
          have hzpos : 0 < P.real (V ⁻¹' {z} ∩ W ⁻¹' {y}) := mem_condRange_iff_inter.1 hz
          have h1 := (h y hy x hx z hz).1
          rw [condProb_def, condProb_def, preimage_inter_prod_pair, preimage_prod_pair] at h1
          exact (div_eq_div_iff hzpos.ne' hypos.ne').1 h1
        · have hz0 : P.real (V ⁻¹' {z} ∩ W ⁻¹' {y}) = 0 := by
            have h := condProb_eq_zero_of_notMem_condRange hz
            rw [← mul_condProb_eq (mem_rvRange_iff.1 hy), h, mul_zero, eq_comm]
          have hxyz0 : P.real (U ⁻¹' {x} ∩ (V ⁻¹' {z} ∩ W ⁻¹' {y})) = 0 :=
            le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hz0)
              measureReal_nonneg
          simp [hz0, hxyz0]
      · have hx0 : P.real (U ⁻¹' {x} ∩ W ⁻¹' {y}) = 0 := by
          have h := condProb_eq_zero_of_notMem_condRange hx
          rw [← mul_condProb_eq (mem_rvRange_iff.1 hy), h, mul_zero, eq_comm]
        have hxyz0 : P.real (U ⁻¹' {x} ∩ (V ⁻¹' {z} ∩ W ⁻¹' {y})) = 0 := by
          have hsub : U ⁻¹' {x} ∩ (V ⁻¹' {z} ∩ W ⁻¹' {y}) ⊆ U ⁻¹' {x} ∩ W ⁻¹' {y} := by
            intro ω hω; exact ⟨hω.1, hω.2.2⟩
          exact le_antisymm ((measureReal_mono hsub).trans_eq hx0) measureReal_nonneg
        simp [hx0, hxyz0]
    · have hy0 : P.real (W ⁻¹' {y}) = 0 := measureReal_eq_zero_of_notMem_rvRange hy
      have hxy0 : P.real (U ⁻¹' {x} ∩ W ⁻¹' {y}) = 0 :=
        le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hy0) measureReal_nonneg
      simp [hy0, hxy0]
  · have hypos : 0 < P.real (W ⁻¹' {y}) := mem_rvRange_iff.1 hy
    have hxpos : 0 < P.real (U ⁻¹' {x} ∩ W ⁻¹' {y}) := mem_condRange_iff_inter.1 hx
    have hzpos : 0 < P.real (V ⁻¹' {z} ∩ W ⁻¹' {y}) := mem_condRange_iff_inter.1 hz
    have hmul := h x z y
    refine ⟨?_, ?_⟩
    · rw [condProb_def, condProb_def, preimage_inter_prod_pair, preimage_prod_pair,
        div_eq_div_iff hzpos.ne' hypos.ne']
      exact hmul
    · rw [condProb_def, condProb_def, preimage_inter_prod_pair, preimage_prod_pair,
        div_eq_div_iff hxpos.ne' hypos.ne']
      have hset : V ⁻¹' {z} ∩ (U ⁻¹' {x} ∩ W ⁻¹' {y}) =
          U ⁻¹' {x} ∩ (V ⁻¹' {z} ∩ W ⁻¹' {y}) := by
        ext ω; simp [and_left_comm]
      rw [hset, mul_comm (P.real (V ⁻¹' {z} ∩ W ⁻¹' {y}))]
      exact hmul

/-- Sufficient product-factorization condition for `CondIndep`. -/
theorem condIndep_of_mul_eq [Fintype X] [Fintype Z] [Fintype Y]
    {P : Measure Ω} [IsFiniteMeasure P] {U : Ω → X} {V : Ω → Z} {W : Ω → Y}
    (h : ∀ (x : X) (z : Z) (y : Y),
      P.real (U ⁻¹' {x} ∩ (V ⁻¹' {z} ∩ W ⁻¹' {y})) * P.real (W ⁻¹' {y}) =
        P.real (U ⁻¹' {x} ∩ W ⁻¹' {y}) * P.real (V ⁻¹' {z} ∩ W ⁻¹' {y})) :
    CondIndep P U V W :=
  condIndep_iff_mul_eq.2 h

/-- Equivalence between `CondIndep P U V W` and vanishing conditional mutual information. -/
theorem condIndep_iff_condMutualInfoRVReal_eq_zero [Fintype X] [Fintype Z] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X} {V : Ω → Z} {W : Ω → Y}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    CondIndep P U V W ↔ InformationTheory.condMutualInfoRVReal U V W P = 0 := by
  rw [condIndep_iff_mul_eq, condMutualInfoRVReal_eq_zero_iff hU hV hW]

/-- **Deconditioning inequality**: conditioning on `(V, W)` cannot exceed conditioning on `W`. -/
theorem condEntropy2_prod_right_le [Fintype X] [Fintype Z] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X} {V : Ω → Z} {W : Ω → Y}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condEntropy2 P U (fun ω ↦ (V ω, W ω)) ≤ condEntropy2 P U W :=
  div_le_div_of_nonneg_right (condEntropyRVReal_prod_right_le hU hV hW)
    (Real.log_pos (by norm_num)).le

/-- **Deconditioning equality characterization**:
$\mathbb{H}(U \mid V, W) = \mathbb{H}(U \mid W)$ if and only if $U$ and $V$ are conditionally
independent given $W$. -/
theorem condEntropy2_prod_right_eq_iff [Fintype X] [Fintype Z] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X} {V : Ω → Z} {W : Ω → Y}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condEntropy2 P U (fun ω ↦ (V ω, W ω)) = condEntropy2 P U W ↔ CondIndep P U V W := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [condEntropy2_def, condEntropy2_def, div_left_inj₀ hlog.ne', eq_comm, ← sub_eq_zero,
    ← condMutualInfoRVReal_eq_cond_sub hU hV hW,
    condIndep_iff_condMutualInfoRVReal_eq_zero hU hV hW]

end CondIndepAndDeconditioning

section Gluing

variable {α β γ : Type*}

/-- Explicit Markov-kernel gluing of two probability mass functions `pAB : PMF (α × β)` and
`pBC : PMF (β × γ)` along a common marginal on `β`. -/
def gluedPMF [Fintype α] [Fintype β] [Fintype γ]
    (pAB : PMF (α × β)) (pBC : PMF (β × γ)) (h : pAB.map Prod.snd = pBC.map Prod.fst) :
    PMF (α × β × γ) :=
  PMF.ofFintype
    (fun x ↦ pAB (x.1, x.2.1) * pBC (x.2.1, x.2.2) * (pAB.map Prod.snd x.2.1)⁻¹) (by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum]
      have hterm : ∀ (a : α) (b : β),
          (pAB (a, b) * ∑ c : γ, pBC (b, c)) * (pAB.map Prod.snd b)⁻¹ = pAB (a, b) := by
        intro a b
        have hsumc : ∑ c : γ, pBC (b, c) = pAB.map Prod.snd b := by
          rw [← PMF.map_fst_apply_fintype pBC b, ← h]
        rw [hsumc]
        by_cases hb : pAB.map Prod.snd b = 0
        · have hab0 : pAB (a, b) = 0 := by
            have hle : pAB (a, b) ≤ ∑ a' : α, pAB (a', b) :=
              Finset.single_le_sum (f := fun a' ↦ pAB (a', b)) (fun _ _ ↦ zero_le)
                (Finset.mem_univ a)
            rw [← PMF.map_snd_apply_fintype pAB b, hb] at hle
            exact le_antisymm hle zero_le
          simp [hab0, hb]
        · rw [mul_assoc, ENNReal.mul_inv_cancel hb ((pAB.map Prod.snd).apply_ne_top b), mul_one]
      simp_rw [hterm]
      exact (Fintype.sum_prod_type fun x : α × β ↦ pAB x).symm.trans
        ((tsum_fintype fun x : α × β ↦ pAB x).symm.trans pAB.tsum_coe))

/-- Definitional unfolding of `gluedPMF`. -/
lemma gluedPMF_def [Fintype α] [Fintype β] [Fintype γ]
    (pAB : PMF (α × β)) (pBC : PMF (β × γ)) (h : pAB.map Prod.snd = pBC.map Prod.fst) :
    (gluedPMF pAB pBC h : α × β × γ → ℝ≥0∞) =
      fun x ↦ pAB (x.1, x.2.1) * pBC (x.2.1, x.2.2) * (pAB.map Prod.snd x.2.1)⁻¹ := rfl

/-- Pointwise evaluation of `gluedPMF`. -/
@[simp, grind =]
lemma gluedPMF_apply [Fintype α] [Fintype β] [Fintype γ]
    (pAB : PMF (α × β)) (pBC : PMF (β × γ)) (h : pAB.map Prod.snd = pBC.map Prod.fst)
    (x : α × β × γ) :
    gluedPMF pAB pBC h x =
      pAB (x.1, x.2.1) * pBC (x.2.1, x.2.2) * (pAB.map Prod.snd x.2.1)⁻¹ := rfl

/-- The `(α × β)` marginal of `gluedPMF pAB pBC h` is `pAB`. -/
@[simp]
theorem gluedPMF_map_left [Fintype α] [Fintype β] [Fintype γ]
    (pAB : PMF (α × β)) (pBC : PMF (β × γ)) (h : pAB.map Prod.snd = pBC.map Prod.fst) :
    (gluedPMF pAB pBC h).map (fun x ↦ (x.1, x.2.1)) = pAB := by
  classical
  ext ⟨a, b⟩
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · trans (∑ c : γ, gluedPMF pAB pBC h (a, b, c))
      · exact Finset.sum_congr rfl fun c _ ↦ by simp
      · simp_rw [gluedPMF_apply, ← Finset.sum_mul, ← Finset.mul_sum]
        have hsumc : ∑ c : γ, pBC (b, c) = pAB.map Prod.snd b := by
          rw [← PMF.map_fst_apply_fintype pBC b, ← h]
        rw [hsumc]
        by_cases hb : pAB.map Prod.snd b = 0
        · have hab0 : pAB (a, b) = 0 := by
            have hle : pAB (a, b) ≤ ∑ a' : α, pAB (a', b) :=
              Finset.single_le_sum (f := fun a' ↦ pAB (a', b)) (fun _ _ ↦ zero_le)
                (Finset.mem_univ a)
            rw [← PMF.map_snd_apply_fintype pAB b, hb] at hle
            exact le_antisymm hle zero_le
          simp [hab0, hb]
        · rw [mul_assoc, ENNReal.mul_inv_cancel hb ((pAB.map Prod.snd).apply_ne_top b), mul_one]
    · intro b' _ hb'; refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [ite_eq_right (fun he ↦ hb' (congrArg Prod.snd he).symm)]
    · intro hb'; exact absurd (Finset.mem_univ b) hb'
  · intro a' _ ha'; refine Finset.sum_eq_zero fun b' _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    rw [ite_eq_right (fun he ↦ ha' (congrArg Prod.fst he).symm)]
  · intro ha'; exact absurd (Finset.mem_univ a) ha'

/-- The `(β × γ)` marginal of `gluedPMF pAB pBC h` is `pBC`. -/
@[simp]
theorem gluedPMF_map_right [Fintype α] [Fintype β] [Fintype γ]
    (pAB : PMF (α × β)) (pBC : PMF (β × γ)) (h : pAB.map Prod.snd = pBC.map Prod.fst) :
    (gluedPMF pAB pBC h).map (fun x ↦ (x.2.1, x.2.2)) = pBC := by
  classical
  ext ⟨b, c⟩
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  trans (∑ a : α, gluedPMF pAB pBC h (a, b, c))
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'; rw [ite_eq_right (fun he ↦ hc' (congrArg Prod.snd he).symm)]
      · intro hc'; exact absurd (Finset.mem_univ c) hc'
    · intro b' _ hb'; refine Finset.sum_eq_zero fun c' _ ↦ ?_
      rw [ite_eq_right (fun he ↦ hb' (congrArg Prod.fst he).symm)]
    · intro hb'; exact absurd (Finset.mem_univ b) hb'
  · simp_rw [gluedPMF_apply, ← Finset.sum_mul, ← PMF.map_snd_apply_fintype pAB b]
    by_cases hb : pAB.map Prod.snd b = 0
    · have hbc0 : pBC (b, c) = 0 := by
        have hle : pBC (b, c) ≤ ∑ c' : γ, pBC (b, c') :=
          Finset.single_le_sum (f := fun c' ↦ pBC (b, c')) (fun _ _ ↦ zero_le)
            (Finset.mem_univ c)
        rw [← PMF.map_fst_apply_fintype pBC b, ← h, hb] at hle
        exact le_antisymm hle zero_le
      simp [hb, hbc0]
    · rw [mul_assoc, mul_comm (pBC (b, c)), ← mul_assoc,
        ENNReal.mul_inv_cancel hb ((pAB.map Prod.snd).apply_ne_top b), one_mul]

/-- Under `gluedPMF pAB pBC h`, the first and third coordinates are conditionally independent given
the middle coordinate. -/
theorem condIndep_gluedPMF [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (pAB : PMF (α × β)) (pBC : PMF (β × γ)) (h : pAB.map Prod.snd = pBC.map Prod.fst) :
    CondIndep (gluedPMF pAB pBC h).toMeasure
      Prod.fst (Prod.snd ∘ Prod.snd) (Prod.fst ∘ Prod.snd) := by
  set P := (gluedPMF pAB pBC h).toMeasure
  have hm_B : Measurable (Prod.fst ∘ Prod.snd : α × β × γ → β) :=
    measurable_fst.comp measurable_snd
  have hm_AB : Measurable (fun x : α × β × γ ↦ (x.1, x.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hm_BC : Measurable (fun x : α × β × γ ↦ (x.2.1, x.2.2)) :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)
  refine condIndep_of_mul_eq fun a c b ↦ ?_
  have hL1 : P.real (Prod.fst ⁻¹' {a} ∩
      ((Prod.snd ∘ Prod.snd) ⁻¹' {c} ∩ (Prod.fst ∘ Prod.snd) ⁻¹' {b})) =
      (gluedPMF pAB pBC h (a, b, c)).toReal := by
    rw [show Prod.fst ⁻¹' {a} ∩ ((Prod.snd ∘ Prod.snd) ⁻¹' {c} ∩ (Prod.fst ∘ Prod.snd) ⁻¹' {b}) =
        ({(a, b, c)} : Set (α × β × γ)) by ext ⟨x, y, z⟩; simp [Prod.ext_iff]; tauto,
      Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hB : P.real ((Prod.fst ∘ Prod.snd) ⁻¹' {b}) = (pAB.map Prod.snd b).toReal := by
    have hmap : P.map (Prod.fst ∘ Prod.snd) = (pAB.map Prod.snd).toMeasure := by
      have hm : (gluedPMF pAB pBC h).map (Prod.fst ∘ Prod.snd) = pAB.map Prod.snd := by
        rw [show (Prod.fst ∘ Prod.snd : α × β × γ → β) =
            Prod.snd ∘ (fun x ↦ (x.1, x.2.1)) from rfl, ← PMF.map_comp, gluedPMF_map_left]
      rw [← hm, ← PMF.toMeasure_map _ _ hm_B]
    rw [Measure.real, ← Measure.map_apply hm_B (measurableSet_singleton b), hmap,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  have hAB : P.real (Prod.fst ⁻¹' {a} ∩ (Prod.fst ∘ Prod.snd) ⁻¹' {b}) = (pAB (a, b)).toReal := by
    have hmap : P.map (fun x : α × β × γ ↦ (x.1, x.2.1)) = pAB.toMeasure := by
      rw [← gluedPMF_map_left pAB pBC h, ← PMF.toMeasure_map _ _ hm_AB]
    rw [show Prod.fst ⁻¹' {a} ∩ (Prod.fst ∘ Prod.snd) ⁻¹' {b} =
        (fun x : α × β × γ ↦ (x.1, x.2.1)) ⁻¹' {(a, b)} by ext x; simp [Prod.ext_iff],
      Measure.real, ← Measure.map_apply hm_AB (measurableSet_singleton _),
      hmap, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hBC : P.real ((Prod.snd ∘ Prod.snd) ⁻¹' {c} ∩ (Prod.fst ∘ Prod.snd) ⁻¹' {b}) =
      (pBC (b, c)).toReal := by
    have hmap : P.map (fun x : α × β × γ ↦ (x.2.1, x.2.2)) = pBC.toMeasure := by
      rw [← gluedPMF_map_right pAB pBC h, ← PMF.toMeasure_map _ _ hm_BC]
    rw [show (Prod.snd ∘ Prod.snd) ⁻¹' {c} ∩ (Prod.fst ∘ Prod.snd) ⁻¹' {b} =
        (fun x : α × β × γ ↦ (x.2.1, x.2.2)) ⁻¹' {(b, c)} by
        ext x; simp [Prod.ext_iff, and_comm],
      Measure.real, ← Measure.map_apply hm_BC (measurableSet_singleton _),
      hmap, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [hL1, hB, hAB, hBC, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  congr 1
  rw [gluedPMF_apply]
  by_cases hb : pAB.map Prod.snd b = 0
  · have hab0 : pAB (a, b) = 0 := by
      have hle : pAB (a, b) ≤ ∑ a' : α, pAB (a', b) :=
        Finset.single_le_sum (f := fun a' ↦ pAB (a', b)) (fun _ _ ↦ zero_le) (Finset.mem_univ a)
      rw [← PMF.map_snd_apply_fintype pAB b, hb] at hle
      exact le_antisymm hle zero_le
    simp [hab0, hb]
  · rw [mul_assoc, ENNReal.inv_mul_cancel hb ((pAB.map Prod.snd).apply_ne_top b), mul_one]

/-- **Distribution Gluing Lemma**: given pairs `(A, B₁)` and `(B₂, C)` with identically
distributed middle components `B₁` and `B₂`, there exists a joint distribution on `α × β × γ`
with marginals `(A, B₁)` and `(B₂, C)` under which the outer coordinates are conditionally
independent given the middle coordinate. -/
theorem exists_glued_rv {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {A : Ω₁ → α} {B₁ : Ω₁ → β} {B₂ : Ω₂ → β} {C : Ω₂ → γ}
    (hA : AEMeasurable A P₁) (hB₁ : AEMeasurable B₁ P₁)
    (hB₂ : AEMeasurable B₂ P₂) (hC : AEMeasurable C P₂)
    (hB : P₁.map B₁ = P₂.map B₂) :
    ∃ P' : PMF (α × β × γ),
      P'.toMeasure.map (fun x ↦ (x.1, x.2.1)) = P₁.map (fun ω ↦ (A ω, B₁ ω)) ∧
      P'.toMeasure.map (fun x ↦ (x.2.1, x.2.2)) = P₂.map (fun ω ↦ (B₂ ω, C ω)) ∧
      CondIndep P'.toMeasure Prod.fst (Prod.snd ∘ Prod.snd) (Prod.fst ∘ Prod.snd) := by
  have _ : IsProbabilityMeasure (P₁.map (fun ω ↦ (A ω, B₁ ω))) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hA.prodMk hB₁) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure (P₂.map (fun ω ↦ (B₂ ω, C ω))) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hB₂.prodMk hC) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let pAB : PMF (α × β) := (P₁.map (fun ω ↦ (A ω, B₁ ω))).toPMF
  let pBC : PMF (β × γ) := (P₂.map (fun ω ↦ (B₂ ω, C ω))).toPMF
  have hpAB : pAB.toMeasure = P₁.map (fun ω ↦ (A ω, B₁ ω)) := Measure.toPMF_toMeasure _
  have hpBC : pBC.toMeasure = P₂.map (fun ω ↦ (B₂ ω, C ω)) := Measure.toPMF_toMeasure _
  have hmarg : pAB.map Prod.snd = pBC.map Prod.fst := by
    rw [← PMF.toMeasure_inj, ← PMF.toMeasure_map _ _ measurable_snd,
      ← PMF.toMeasure_map _ _ measurable_fst, hpAB, hpBC]
    rw [← Measure.snd, ← Measure.fst, Measure.snd_map_prodMk₀ hA hB₁,
      Measure.fst_map_prodMk₀ hB₂ hC, hB]
  have hm_AB : Measurable (fun x : α × β × γ ↦ (x.1, x.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hm_BC : Measurable (fun x : α × β × γ ↦ (x.2.1, x.2.2)) :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)
  refine ⟨gluedPMF pAB pBC hmarg, ?_, ?_, condIndep_gluedPMF pAB pBC hmarg⟩
  · rw [PMF.toMeasure_map _ _ hm_AB, gluedPMF_map_left, hpAB]
  · rw [PMF.toMeasure_map _ _ hm_BC, gluedPMF_map_right, hpBC]

/-- Single-space specialization of `exists_glued_rv` when `(A, B₁)` and `(B₂, C)` live on the
same probability space `(Ω, P)`. -/
theorem exists_glued_rv_same_space {Ω : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → α} {B₁ B₂ : Ω → β} {C : Ω → γ}
    (hA : AEMeasurable A P) (hB₁ : AEMeasurable B₁ P)
    (hB₂ : AEMeasurable B₂ P) (hC : AEMeasurable C P)
    (hB : P.map B₁ = P.map B₂) :
    ∃ P' : PMF (α × β × γ),
      P'.toMeasure.map (fun x ↦ (x.1, x.2.1)) = P.map (fun ω ↦ (A ω, B₁ ω)) ∧
      P'.toMeasure.map (fun x ↦ (x.2.1, x.2.2)) = P.map (fun ω ↦ (B₂ ω, C ω)) ∧
      CondIndep P'.toMeasure Prod.fst (Prod.snd ∘ Prod.snd) (Prod.fst ∘ Prod.snd) :=
  exists_glued_rv hA hB₁ hB₂ hC hB

end Gluing

end Papers.arxiv_2505_03903

end
