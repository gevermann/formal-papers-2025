module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Staiger, "A note on Automatic Baire
   property", arXiv:2505.18626, https://arxiv.org/abs/2505.18626. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18626.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Data.List.TFAE

import Cslib.Computability.Automata.NA.Pair
import Cslib.Computability.Languages.Congruences.BuchiCongruence
import Cslib.Computability.Languages.Language
import Cslib.Foundations.Combinatorics.InfiniteGraphRamsey
import Cslib.Foundations.Data.OmegaSequence.Flatten
import Cslib.Foundations.Data.OmegaSequence.Init
import Cslib.Foundations.Data.OmegaSequence.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Baire.Lemmas

/-!
# Measure and Category for Regular ω-Languages

This module formalizes Section 2 (`Measure and Category`, `sec.meascat`) and the equidistribution
measure `μ_=` of Section 4 (`main.tex:348-351`) from Ludwig Staiger,
*A note on Automatic Baire property* (`arXiv:2505.18626`).

## Main definitions

* `Papers.arxiv_2505_18626.IsBalancedMeasure`: the balance condition (Definition 1, `def.bala`).
* `Papers.arxiv_2505_18626.equidistMeasure`: the equidistribution (uniform product) probability
  measure `μ_=` on Cantor space `X^ω`.
* `Papers.arxiv_2505_18626.languageWeight` and `IsPrefixFree`: the Kraft-style weight `σ_X(W)`
  and prefix-free languages.
* `Papers.arxiv_2505_18626.regMeagreUnion`: the union `R_0` of all regular meagre ω-languages.

## Main results

* `Papers.arxiv_2505_18626.measure_wordCylinder_eq_sum`: `μ(w · X^ω) = ∑_x μ(wx · X^ω)`.
* `Papers.arxiv_2505_18626.equidistMeasure_wordCylinder`, `support_equidistMeasure`,
  `isBalancedMeasure_equidistMeasure`, `equidistMeasure_prefixFree_hmul_top`,
  `equidistMeasure_cons_image`.
* `Papers.arxiv_2505_18626.exists_wordCylinder_diff_isMeagre_and_measure_zero`:
  if a regular ω-language `F` contains a disjunctive ω-word, then there is a word `v` such that
  `v · X^ω \ F` is both meagre and `μ`-null for every finite full-support balanced measure `μ`.
* `Papers.arxiv_2505_18626.measure_category_regular_tfae`: Theorem 3 (`th.MCreg`, Staiger 1998),
  four-way equivalence of measure and category for regular ω-languages.
* `Papers.arxiv_2505_18626.regMeagreUnion_eq_iUnion_compl_infix`: Equation (1) (`eq.R0`).
-/

public section

namespace Papers.arxiv_2505_18626

open Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

variable {X : Type*}

/-! ### Borel measurability, cylinder additivity, support, and balance condition -/

/-- Every word cylinder is Borel measurable. -/
theorem measurableSet_wordCylinder (w : List X) [MeasurableSpace (ωSequence X)]
    [BorelSpace (ωSequence X)] : MeasurableSet (wordCylinder w) :=
  (isOpen_wordCylinder w).measurableSet

/-- Finite additivity of any measure on a ball `w · X^ω = ⋃_{x ∈ X} wx · X^ω`
(`main.tex:170-171`). -/
theorem measure_wordCylinder_eq_sum (w : List X) [Fintype X] [MeasurableSpace (ωSequence X)]
    [BorelSpace (ωSequence X)] (μ : Measure (ωSequence X)) :
    μ (wordCylinder w) = ∑ x : X, μ (wordCylinder (w ++ [x])) := by
  rw [wordCylinder_eq_iUnion_append_singleton,
    measure_iUnion (pairwiseDisjoint_wordCylinder_append_singleton w)
      (fun x ↦ measurableSet_wordCylinder (w ++ [x])),
    tsum_fintype]

/-- `μ.support = Set.univ` iff every word cylinder has positive `μ`-measure. -/
theorem measure_support_eq_univ_iff_wordCylinder_pos (X : Type*) [Nonempty X]
    [MeasurableSpace (ωSequence X)] (μ : Measure (ωSequence X)) :
    μ.support = Set.univ ↔ ∀ w : List X, 0 < μ (wordCylinder w) := by
  rw [Measure.support_eq_forall_isOpen]
  constructor
  · intro h w
    obtain ⟨ξ, hξ⟩ := wordCylinder_nonempty (X := X) w
    have hmem : ξ ∈ { x : ωSequence X | ∀ u, x ∈ u → IsOpen u → 0 < μ u } := by
      rw [h]
      exact Set.mem_univ ξ
    exact hmem (wordCylinder w) hξ (isOpen_wordCylinder w)
  · intro h
    ext ξ
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    intro U hξU hUopen
    obtain ⟨ys, n, hξc, hysub⟩ := ωSequence.nhds_cylinders hξU hUopen
    have hcyl : wordCylinder (ys.take n) = ys.cylinder n := by
      rw [wordCylinder_eq_cylinder (append_mem_wordCylinder (ys.take n) (ys.drop n))]
      simp [ωSequence.append_take_drop]
    exact lt_of_lt_of_le (h (ys.take n)) (measure_mono (hcyl.symm ▸ hysub))

/-- A measure with full support on `ωSequence X` assigns positive measure to every nonempty open
set. -/
theorem isOpenPosMeasure_of_support_eq_univ (X : Type*) [MeasurableSpace (ωSequence X)]
    {μ : Measure (ωSequence X)} (hsupp : μ.support = Set.univ) : μ.IsOpenPosMeasure := by
  refine ⟨fun U hU hne hzero ↦ ?_⟩
  obtain ⟨ξ, hξ⟩ := hne
  have hpos : 0 < μ U := by
    have hmem : ξ ∈ μ.support := by rw [hsupp]; exact Set.mem_univ ξ
    rw [Measure.support_eq_forall_isOpen] at hmem
    exact hmem U hξ hU
  exact (ne_of_gt hpos) hzero

/-- **Definition 1 (`def.bala`, Balance condition)**: A measure `μ` on `X^ω` is *balanced*
(bounded away from zero) if there is `c_μ > 0` such that for every `w ∈ X*` and `x ∈ X`, either
`μ(wx · X^ω) = 0` or `c_μ · μ(w · X^ω) ≤ μ(wx · X^ω)`. -/
def IsBalancedMeasure {m : MeasurableSpace (ωSequence X)}
    (μ : @Measure (ωSequence X) m) : Prop :=
  ∃ c : ℝ≥0, 0 < c ∧ ∀ (w : List X) (x : X),
    μ (wordCylinder (w ++ [x])) = 0 ∨
      (c : ℝ≥0∞) * μ (wordCylinder w) ≤ μ (wordCylinder (w ++ [x]))

/-- Iterated balance inequality for a full-support balanced measure, normalized to `c ≤ 1`. -/
theorem IsBalancedMeasure.exists_const_le_one (X : Type*) [Nonempty X]
    [MeasurableSpace (ωSequence X)]
    {μ : Measure (ωSequence X)} (hbal : IsBalancedMeasure μ) (hsupp : μ.support = Set.univ) :
    ∃ c : ℝ≥0, 0 < c ∧ c ≤ 1 ∧ ∀ w v : List X,
      (c : ℝ≥0∞) ^ v.length * μ (wordCylinder w) ≤ μ (wordCylinder (w ++ v)) := by
  obtain ⟨c₀, hc₀pos, hstep⟩ := hbal
  refine ⟨min c₀ 1, lt_min hc₀pos zero_lt_one, min_le_right _ _, fun w v ↦ ?_⟩
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton u x ih =>
    have hpos : 0 < μ (wordCylinder (w ++ u ++ [x])) :=
      (measure_support_eq_univ_iff_wordCylinder_pos X μ).mp hsupp (w ++ u ++ [x])
    have hone : (c₀ : ℝ≥0∞) * μ (wordCylinder (w ++ u)) ≤ μ (wordCylinder (w ++ u ++ [x])) :=
      (hstep (w ++ u) x).resolve_left (ne_of_gt hpos)
    have hle : ((min c₀ 1 : ℝ≥0) : ℝ≥0∞) ≤ (c₀ : ℝ≥0∞) :=
      ENNReal.coe_le_coe.mpr (min_le_left _ _)
    calc
      ((min c₀ 1 : ℝ≥0) : ℝ≥0∞) ^ (u ++ [x]).length * μ (wordCylinder w)
          = ((min c₀ 1 : ℝ≥0) : ℝ≥0∞) *
              (((min c₀ 1 : ℝ≥0) : ℝ≥0∞) ^ u.length * μ (wordCylinder w)) := by
            rw [List.length_append, List.length_singleton, pow_succ', mul_assoc]
      _ ≤ ((min c₀ 1 : ℝ≥0) : ℝ≥0∞) * μ (wordCylinder (w ++ u)) := by gcongr
      _ ≤ (c₀ : ℝ≥0∞) * μ (wordCylinder (w ++ u)) := by gcongr
      _ ≤ μ (wordCylinder (w ++ u ++ [x])) := hone
      _ = μ (wordCylinder (w ++ (u ++ [x]))) := by rw [List.append_assoc]

/-! ### Equidistribution measure `μ_=` and language weight `σ_X` -/

/-- Auxiliary uniform probability measure on `WithDiscreteTopology X`. -/
private noncomputable def uniformLetterMeasure (X : Type*) [Fintype X] :
    @Measure (WithDiscreteTopology X) ⊤ :=
  (Fintype.card X : ℝ≥0∞)⁻¹ • @Measure.count (WithDiscreteTopology X) ⊤

private lemma isProbabilityMeasure_uniformLetterMeasure (X : Type*) [Fintype X] [Nonempty X] :
    @IsProbabilityMeasure (WithDiscreteTopology X) ⊤ (uniformLetterMeasure X) := by
  let _ : MeasurableSpace (WithDiscreteTopology X) := ⊤
  refine ⟨?_⟩
  change ((Fintype.card X : ℝ≥0∞)⁻¹ • @Measure.count (WithDiscreteTopology X) ⊤) Set.univ = 1
  rw [smul_apply, smul_eq_mul]
  have hcard : @Measure.count (WithDiscreteTopology X) ⊤ Set.univ = (Fintype.card X : ℝ≥0∞) := by
    rw [Measure.count_univ]
    have heq : ENat.card (WithDiscreteTopology X) = Fintype.card X := by
      let e := WithTopology.equiv X (⊥ : TopologicalSpace X)
      have : Fintype (WithDiscreteTopology X) := Fintype.ofEquiv X e.symm
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_congr e]
    simp [heq]
  rw [hcard]
  have hne0 : (Fintype.card X : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top _)

/-- The equidistribution (uniform product) probability measure `μ_=` on Cantor space `X^ω`
(`main.tex:348-351`). -/
noncomputable def equidistMeasure (X : Type*) [Fintype X] [Nonempty X]
    [MeasurableSpace (ωSequence X)] : Measure (ωSequence X) :=
  let _ : MeasurableSpace (WithDiscreteTopology X) := ⊤
  let _ : IsProbabilityMeasure (uniformLetterMeasure X) :=
    isProbabilityMeasure_uniformLetterMeasure X
  (Measure.infinitePi (fun _ : ℕ ↦ uniformLetterMeasure X)).map ωSequence.homeomorph.symm

/-- Measurability of `ωSequence.homeomorph.symm` from the product σ-algebra on
`ℕ → WithDiscreteTopology X` to any Borel σ-algebra on `ωSequence X`. -/
private lemma measurable_homeomorph_symm [Finite X] [MeasurableSpace (ωSequence X)]
    [BorelSpace (ωSequence X)] :
    @Measurable (ℕ → WithDiscreteTopology X) (ωSequence X)
      (@MeasurableSpace.pi ℕ (fun _ ↦ WithDiscreteTopology X) (fun _ ↦ ⊤)) _
      ωSequence.homeomorph.symm := by
  let _ : MeasurableSpace (WithDiscreteTopology X) := ⊤
  have : DiscreteMeasurableSpace (WithDiscreteTopology X) := ⟨fun _ ↦ trivial⟩
  have : BorelSpace (WithDiscreteTopology X) := by
    refine ⟨le_antisymm ?_ le_top⟩
    intro s _
    exact MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)
  have : Countable (WithDiscreteTopology X) :=
    (WithTopology.equiv X (⊥ : TopologicalSpace X)).symm.surjective.countable
  have : SecondCountableTopology (WithDiscreteTopology X) := inferInstance
  have : BorelSpace (ℕ → WithDiscreteTopology X) := Pi.borelSpace
  exact ωSequence.homeomorph.symm.continuous.measurable

/-- `equidistMeasure X` is a probability measure on Cantor space. -/
theorem isProbabilityMeasure_equidistMeasure (X : Type*) [Fintype X] [Nonempty X]
    [MeasurableSpace (ωSequence X)] [BorelSpace (ωSequence X)] :
    IsProbabilityMeasure (equidistMeasure X) := by
  let _ : MeasurableSpace (WithDiscreteTopology X) := ⊤
  let _ : IsProbabilityMeasure (uniformLetterMeasure X) :=
    isProbabilityMeasure_uniformLetterMeasure X
  refine ⟨?_⟩
  change ((Measure.infinitePi (fun _ : ℕ ↦ uniformLetterMeasure X)).map
    ωSequence.homeomorph.symm) Set.univ = 1
  rw [Measure.map_apply (measurable_homeomorph_symm (X := X)) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- `equidistMeasure X` is a finite measure. -/
theorem isFiniteMeasure_equidistMeasure (X : Type*) [Fintype X] [Nonempty X]
    [MeasurableSpace (ωSequence X)] [BorelSpace (ωSequence X)] :
    IsFiniteMeasure (equidistMeasure X) := by
  have : IsProbabilityMeasure (equidistMeasure X) := isProbabilityMeasure_equidistMeasure X
  infer_instance

/-- Measure of a word cylinder under `equidistMeasure`: `μ_=(w · X^ω) = |X|^{-|w|}`. -/
theorem equidistMeasure_wordCylinder [Fintype X] [Nonempty X] (w : List X)
    [MeasurableSpace (ωSequence X)] [BorelSpace (ωSequence X)] :
    equidistMeasure X (wordCylinder w) = (Fintype.card X : ℝ≥0∞)⁻¹ ^ w.length := by
  let _ : MeasurableSpace (WithDiscreteTopology X) := ⊤
  let _ : IsProbabilityMeasure (uniformLetterMeasure X) :=
    isProbabilityMeasure_uniformLetterMeasure X
  change ((Measure.infinitePi (fun _ : ℕ ↦ uniformLetterMeasure X)).map
    ωSequence.homeomorph.symm) (wordCylinder w) = _
  rw [Measure.map_apply (measurable_homeomorph_symm (X := X)) (measurableSet_wordCylinder w)]
  let t : ℕ → Set (WithDiscreteTopology X) := fun i ↦
    if h : i < w.length then {WithTopology.toTopology ⊥ w[i]} else Set.univ
  have hpre : ωSequence.homeomorph.symm ⁻¹' wordCylinder w =
      Set.pi (↑(Finset.range w.length)) t := by
    ext f
    simp only [mem_preimage, mem_wordCylinder_iff_forall, ωSequence.homeomorph_symm_apply,
      ωSequence.get_fun, Set.mem_pi, Finset.mem_coe, Finset.mem_range, t]
    constructor
    · intro h i hi
      simp only [hi, ↓reduceDIte, mem_singleton_iff]
      have := h i hi
      exact (WithTopology.equiv X (⊥ : TopologicalSpace X)).injective (by simpa using this)
    · intro h i hi
      have := h i hi
      simp only [hi, ↓reduceDIte, mem_singleton_iff] at this
      simpa using congrArg WithTopology.ofTopology this
  rw [hpre]
  rw [Measure.infinitePi_pi (fun _ : ℕ ↦ uniformLetterMeasure X) (s := Finset.range w.length)
    (t := t) (fun _ _ ↦ trivial)]
  have hterm : ∀ i ∈ Finset.range w.length,
      uniformLetterMeasure X (t i) = (Fintype.card X : ℝ≥0∞)⁻¹ := by
    intro i hi
    have hlt : i < w.length := Finset.mem_range.mp hi
    simp only [t, hlt, ↓reduceDIte, uniformLetterMeasure, smul_apply, smul_eq_mul]
    have hsing : @Measure.count (WithDiscreteTopology X) ⊤
        {WithTopology.toTopology ⊥ w[i]} = 1 := by
      rw [Measure.count_singleton]
    rw [hsing, mul_one]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]

/-- The equidistribution measure has full support `supp(μ_=) = X^ω`. -/
theorem support_equidistMeasure (X : Type*) [Fintype X] [Nonempty X]
    [MeasurableSpace (ωSequence X)] [BorelSpace (ωSequence X)] :
    (equidistMeasure X).support = Set.univ := by
  rw [measure_support_eq_univ_iff_wordCylinder_pos X]
  intro w
  rw [equidistMeasure_wordCylinder]
  exact ENNReal.pow_pos (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)) _

/-- The equidistribution measure trivially satisfies the balance condition (`main.tex:413`). -/
theorem isBalancedMeasure_equidistMeasure (X : Type*) [Fintype X] [Nonempty X]
    [MeasurableSpace (ωSequence X)] [BorelSpace (ωSequence X)] :
    IsBalancedMeasure (equidistMeasure X) := by
  refine ⟨(Fintype.card X : ℝ≥0)⁻¹, ?_, fun w x ↦ Or.inr ?_⟩
  · exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  · rw [equidistMeasure_wordCylinder, equidistMeasure_wordCylinder,
      List.length_append, List.length_singleton, pow_succ']
    have hcoe : (((Fintype.card X : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) = (Fintype.card X : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
    rw [hcoe]

/-- The Kraft weight `σ_X(W) := ∑_{w ∈ W} |X|^{-|w|}` of a language `W ⊆ X*` (`main.tex:349`). -/
noncomputable def languageWeight [Fintype X] (W : Language X) : ℝ≥0∞ :=
  ∑' w : W.toSet, (Fintype.card X : ℝ≥0∞)⁻¹ ^ w.1.length

/-- Unfolding formula for `languageWeight`. -/
theorem languageWeight_eq [Fintype X] (W : Language X) :
    languageWeight W = ∑' w : W.toSet, (Fintype.card X : ℝ≥0∞)⁻¹ ^ w.1.length := by rfl

/-- A language `W ⊆ X*` is *prefix-free* if `w ⊑ v` and `w, v ∈ W` imply `w = v`
(`main.tex:351`). -/
def IsPrefixFree (W : Language X) : Prop :=
  ∀ w ∈ W, ∀ v ∈ W, w <+: v → w = v

/-- Unfolding lemma for `IsPrefixFree`. -/
theorem isPrefixFree_iff {W : Language X} :
    IsPrefixFree W ↔ ∀ w ∈ W, ∀ v ∈ W, w <+: v → w = v :=
  Iff.rfl

/-- For a prefix-free language `W ⊆ X*`, `μ_=(W · X^ω) = σ_X(W)` (`main.tex:350-351`). -/
theorem equidistMeasure_prefixFree_hmul_top [Fintype X] [Nonempty X]
    {W : Language X} (hW : IsPrefixFree W)
    [MeasurableSpace (ωSequence X)] [BorelSpace (ωSequence X)] :
    equidistMeasure X (W * (⊤ : ωLanguage X)).toSet = languageWeight W := by
  have heq : (W * (⊤ : ωLanguage X)).toSet = ⋃ w : W.toSet, wordCylinder w.1 := by
    ext ξ
    rw [← ωLanguage.mem_def, ωLanguage.mem_hmul]
    simp only [ωLanguage.mem_top, true_and, Set.mem_iUnion, mem_wordCylinder_iff,
      Subtype.exists, exists_prop]
    rfl
  have hdisj : Pairwise (fun u v : W.toSet ↦ Disjoint (wordCylinder u.1) (wordCylinder v.1)) := by
    intro u v huv
    rw [Set.disjoint_left]
    intro ξ hu hv
    rcases prefix_or_prefix_of_mem_wordCylinder hu hv with hpref | hpref
    · exact huv (Subtype.ext (hW u.1 u.2 v.1 v.2 hpref))
    · exact huv (Subtype.ext (hW v.1 v.2 u.1 u.2 hpref)).symm
  rw [heq, measure_iUnion hdisj (fun w ↦ measurableSet_wordCylinder w.1)]
  simp only [equidistMeasure_wordCylinder, languageWeight]

/-- Shifting by prepending a letter scales `equidistMeasure` by `|X|^{-1}`. -/
theorem equidistMeasure_cons_image [Fintype X] [Nonempty X] (x : X)
    [MeasurableSpace (ωSequence X)] [BorelSpace (ωSequence X)]
    {S : Set (ωSequence X)} (hS : MeasurableSet S) :
    equidistMeasure X ((ωSequence.cons x) '' S) =
      (Fintype.card X : ℝ≥0∞)⁻¹ * equidistMeasure X S := by
  have htail_cont : Continuous (ωSequence.tail : ωSequence X → ωSequence X) := by
    rw [continuous_def]
    intro U hU
    rw [ωSequence.isOpen_iff] at hU ⊢
    intro ξ hξ
    obtain ⟨n, hn⟩ := hU ξ.tail hξ
    refine ⟨n + 1, fun η ↦ ?_⟩
    change ((ξ.take (n + 1) ++ω η).tail) ∈ U
    rw [ωSequence.take_succ, ωSequence.cons_append_ωSequence, ωSequence.tail_cons]
    exact hn η
  have htail_meas : Measurable (ωSequence.tail : ωSequence X → ωSequence X) :=
    htail_cont.measurable
  let ν₁ : Measure (ωSequence X) :=
    ((equidistMeasure X).restrict (wordCylinder [x])).map ωSequence.tail
  let ν₂ : Measure (ωSequence X) := (Fintype.card X : ℝ≥0∞)⁻¹ • equidistMeasure X
  have hgen : (‹MeasurableSpace (ωSequence X)›) =
      MeasurableSpace.generateFrom (insert (∅ : Set (ωSequence X)) (Set.range wordCylinder)) := by
    borelize (ωSequence X)
    refine le_antisymm ?_ ?_
    · refine MeasurableSpace.generateFrom_le (fun U hU ↦ ?_)
      obtain ⟨W, hW⟩ := (isOpen_iff_exists_language_hmul_top (E := ωLanguage.ofSet U)).mp hU
      have hUeq : U = ⋃ w ∈ W.toSet, wordCylinder w := by
        ext ξ
        have hmem : ξ ∈ U ↔ ξ ∈ W * (⊤ : ωLanguage X) := by
          change ξ ∈ ωLanguage.ofSet U ↔ ξ ∈ W * (⊤ : ωLanguage X)
          rw [hW]
        rw [ωLanguage.mem_hmul] at hmem
        simp only [ωLanguage.mem_top, true_and, Set.mem_iUnion, mem_wordCylinder_iff,
          exists_prop] at hmem ⊢
        exact hmem
      rw [hUeq]
      refine MeasurableSet.biUnion (Set.to_countable W.toSet) (fun w _ ↦ ?_)
      exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨w, rfl⟩)
    · refine MeasurableSpace.generateFrom_le ?_
      rintro s (rfl | ⟨w, rfl⟩)
      · exact MeasurableSet.empty
      · exact (isOpen_wordCylinder w).measurableSet
  have hpi : IsPiSystem (insert (∅ : Set (ωSequence X)) (Set.range wordCylinder)) := by
    rintro s (rfl | ⟨u, rfl⟩) t (rfl | ⟨v, rfl⟩) hne
    · simp at hne
    · simp at hne
    · simp at hne
    · obtain ⟨ξ, hξu, hξv⟩ := hne
      rcases prefix_or_prefix_of_mem_wordCylinder hξu hξv with huv | hvu
      · rw [Set.inter_eq_right.mpr (wordCylinder_subset_of_prefix huv)]
        exact Or.inr ⟨v, rfl⟩
      · rw [Set.inter_eq_left.mpr (wordCylinder_subset_of_prefix hvu)]
        exact Or.inr ⟨u, rfl⟩
  have hfin : IsFiniteMeasure (equidistMeasure X) := isFiniteMeasure_equidistMeasure X
  have heq : ν₁ = ν₂ := by
    refine Measure.ext_of_generateFrom_of_iUnion
      (insert (∅ : Set (ωSequence X)) (Set.range wordCylinder))
      (fun _ : ℕ ↦ wordCylinder ([] : List X)) hgen hpi (by simp [Set.iUnion_const])
      (fun _ ↦ Or.inr ⟨[], rfl⟩) (fun _ ↦ ?_) (fun s hs ↦ ?_)
    · simp only [ν₁, wordCylinder_nil, Measure.map_apply htail_meas MeasurableSet.univ,
        preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact measure_ne_top _ _
    · rcases hs with rfl | ⟨w, rfl⟩
      · simp [ν₁, ν₂]
      · simp only [ν₁, ν₂, Measure.map_apply htail_meas (measurableSet_wordCylinder w),
          Measure.restrict_apply (htail_meas (measurableSet_wordCylinder w)),
          smul_apply, smul_eq_mul]
        have hinter : ωSequence.tail ⁻¹' wordCylinder w ∩ wordCylinder [x] =
            wordCylinder (x :: w) := by
          ext ξ
          simp only [mem_inter_iff, mem_preimage, mem_wordCylinder_iff]
          constructor
          · rintro ⟨⟨η, hη⟩, ⟨ζ, hζ⟩⟩
            refine ⟨η, ?_⟩
            rw [ωSequence.cons_append_ωSequence, hη]
            have hhead : ξ.head = x := by
              rw [← hζ, ωSequence.singleton_append_ωSequence, ωSequence.head_cons]
            rw [← hhead, ωSequence.eta]
          · rintro ⟨η, rfl⟩
            refine ⟨⟨η, ?_⟩, ⟨w ++ω η, ?_⟩⟩
            · rw [ωSequence.cons_append_ωSequence, ωSequence.tail_cons]
            · rw [ωSequence.singleton_append_ωSequence, ωSequence.cons_append_ωSequence]
        rw [hinter, equidistMeasure_wordCylinder, equidistMeasure_wordCylinder,
          List.length_cons, pow_succ']
  have hS_eq := congrArg (fun m : Measure (ωSequence X) ↦ m S) heq
  simp only [ν₁, ν₂, Measure.map_apply htail_meas hS,
    Measure.restrict_apply (htail_meas hS), smul_apply, smul_eq_mul] at hS_eq
  have himg : ωSequence.tail ⁻¹' S ∩ wordCylinder [x] = (ωSequence.cons x) '' S := by
    ext ξ
    simp only [mem_inter_iff, mem_preimage, mem_wordCylinder_iff, mem_image]
    constructor
    · rintro ⟨hξS, ⟨ζ, rfl⟩⟩
      refine ⟨ζ, ?_, ?_⟩
      · simpa [ωSequence.singleton_append_ωSequence] using hξS
      · simp
    · rintro ⟨ζ, hζS, rfl⟩
      exact ⟨by simpa using hζS, ⟨ζ, by simp⟩⟩
  rwa [himg] at hS_eq

/-! ### Unified geometric-decay nullity lemma for balanced measures -/

/-- **Uniform-escape nullity lemma**: If `μ` is a finite balanced measure with full support on
`X^ω`, and every cylinder `u · X^ω ⊆ v₀ · X^ω` has a sub-cylinder `(u ++ t) · X^ω` with `|t| ≤ M`
disjoint from `A`, then `μ(A ∩ v₀ · X^ω) = 0`. -/
theorem measure_eq_zero_of_uniform_escape (X : Type*) [Finite X] [Nonempty X]
    [MeasurableSpace (ωSequence X)] [BorelSpace (ωSequence X)]
    {μ : Measure (ωSequence X)} [IsFiniteMeasure μ]
    (hbal : IsBalancedMeasure μ) (hsupp : μ.support = Set.univ)
    {A : Set (ωSequence X)} {v₀ : List X} {M : ℕ} (hM : 0 < M)
    (hesc : ∀ u : List X, v₀ <+: u →
      ∃ t : List X, t.length ≤ M ∧ Disjoint A (wordCylinder (u ++ t))) :
    μ (A ∩ wordCylinder v₀) = 0 := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  obtain ⟨c, hcpos, hcle1, hpow⟩ := IsBalancedMeasure.exists_const_le_one X hbal hsupp
  let q : ℝ≥0 := 1 - c ^ M
  have hcMpos : 0 < c ^ M := pow_pos hcpos M
  have hcMle1 : c ^ M ≤ 1 := pow_le_one₀ (le_of_lt hcpos) hcle1
  have hqlt1 : (q : ℝ≥0∞) < 1 := by
    rw [show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) from rfl, ENNReal.coe_lt_coe]
    exact tsub_lt_self zero_lt_one hcMpos
  have hqadd : (q : ℝ≥0∞) + (c : ℝ≥0∞) ^ M = 1 := by
    rw [← ENNReal.coe_pow, ← ENNReal.coe_add, tsub_add_cancel_of_le hcMle1, ENNReal.coe_one]
  let bad (m : ℕ) : Finset (Fin (v₀.length + m * M) → X) :=
    Finset.univ.filter fun f ↦
      v₀ <+: List.ofFn f ∧ (A ∩ wordCylinder (List.ofFn f)).Nonempty
  let B (m : ℕ) : Set (ωSequence X) :=
    ⋃ f ∈ bad m, wordCylinder (List.ofFn f)
  have hdisj_len : ∀ L : ℕ, Pairwise (fun f g : Fin L → X ↦
      Disjoint (wordCylinder (List.ofFn f)) (wordCylinder (List.ofFn g))) := by
    intro L f g hfg
    rw [Set.disjoint_left]
    intro ξ hf hg
    apply hfg
    funext i
    have h1 := mem_wordCylinder_iff_forall.mp hf i.1 (by simp)
    have h2 := mem_wordCylinder_iff_forall.mp hg i.1 (by simp)
    simp only [List.getElem_ofFn] at h1 h2
    exact h1.symm.trans h2
  have hAsub : ∀ m, A ∩ wordCylinder v₀ ⊆ B m := by
    intro m ξ ⟨hξA, hξv⟩
    let f : Fin (v₀.length + m * M) → X := fun i ↦ ξ i.1
    have hofFn : List.ofFn f = ξ.take (v₀.length + m * M) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp [f]
    have hvpref : v₀ <+: List.ofFn f := by
      rw [hofFn, ← mem_wordCylinder_iff_take.mp hξv]
      exact ωSequence.take_prefix_take_left _ _ _ (by simp)
    have hξf : ξ ∈ wordCylinder (List.ofFn f) := by
      rw [mem_wordCylinder_iff_take, List.length_ofFn, hofFn]
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvpref, ⟨ξ, hξA, hξf⟩⟩) hξf
  have hBmeas : ∀ m, MeasurableSet (B m) := fun m ↦
    Finset.measurableSet_biUnion _ (fun f _ ↦ measurableSet_wordCylinder _)
  have hBmu : ∀ m, μ (B m) = ∑ f ∈ bad m, μ (wordCylinder (List.ofFn f)) := by
    intro m
    exact measure_biUnion_finset (fun f _ g _ hne ↦ hdisj_len _ hne)
      (fun f _ ↦ measurableSet_wordCylinder _)
  have hBsub : ∀ m, B (m + 1) ⊆ B m := by
    intro m ξ hξ
    have hmul : (m + 1) * M = m * M + M := by ring
    rcases Set.mem_iUnion₂.mp hξ with ⟨f', hf', hξf'⟩
    obtain ⟨hv', ⟨ζ, hζA, hζf'⟩⟩ := (Finset.mem_filter.mp hf').2
    let f : Fin (v₀.length + m * M) → X := fun i ↦ f' ⟨i.1, by omega⟩
    have hpref : List.ofFn f <+: List.ofFn f' := by
      refine ⟨(List.ofFn f').drop (v₀.length + m * M), ?_⟩
      apply List.ext_getElem
      · simp only [List.length_append, List.length_ofFn, List.length_drop]
        omega
      · intro i hi1 hi2
        by_cases hi : i < v₀.length + m * M
        · rw [List.getElem_append_left (by simpa using hi)]
          simp [f]
        · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hi), List.getElem_drop]
          simp only [List.length_ofFn, List.getElem_ofFn]
          have hidx : v₀.length + m * M + (i - (v₀.length + m * M)) = i := by omega
          exact congrArg f' (Fin.ext hidx)
    have hv : v₀ <+: List.ofFn f := by
      obtain ⟨r, hr⟩ := hv'
      refine ⟨(List.ofFn f).drop v₀.length, ?_⟩
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        by_cases hi : i < v₀.length
        · rw [List.getElem_append_left hi]
          have h1 : (List.ofFn f')[i]'(by simp; omega) = v₀[i] := by
            simp [← hr, List.getElem_append_left hi]
          have h2 : (List.ofFn f)[i]'(by simpa using hi2) = (List.ofFn f')[i]'(by simp; omega) := by
            simp [f]
          exact h2.trans h1 |>.symm
        · rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_drop]
          congr 1
          omega
    have hζf : ζ ∈ wordCylinder (List.ofFn f) := wordCylinder_subset_of_prefix hpref hζf'
    have hξf : ξ ∈ wordCylinder (List.ofFn f) := wordCylinder_subset_of_prefix hpref hξf'
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, ⟨ζ, hζA, hζf⟩⟩) hξf
  have hdecay : ∀ m, μ (B (m + 1)) ≤ (q : ℝ≥0∞) * μ (B m) := by
    intro m
    have hmul : (m + 1) * M = m * M + M := by ring
    have hsplit : B (m + 1) = ⋃ f ∈ bad m, B (m + 1) ∩ wordCylinder (List.ofFn f) := by
      ext ξ
      simp only [mem_iUnion, mem_inter_iff]
      constructor
      · intro hξ
        rcases Set.mem_iUnion₂.mp (hBsub m hξ) with ⟨f, hf, hξf⟩
        exact ⟨f, hf, hξ, hξf⟩
      · rintro ⟨f, _, hξ, _⟩
        exact hξ
    rw [hsplit, measure_biUnion_finset]
    · rw [hBmu m, Finset.mul_sum]
      refine Finset.sum_le_sum (fun f hf ↦ ?_)
      have hvf : v₀ <+: List.ofFn f := (Finset.mem_filter.mp hf).2.1
      obtain ⟨t, htlen, hdisjA⟩ := hesc (List.ofFn f) hvf
      have hdisjB : Disjoint (B (m + 1)) (wordCylinder (List.ofFn f ++ t)) := by
        rw [Set.disjoint_left]
        intro ξ hξB hξt
        rcases Set.mem_iUnion₂.mp hξB with ⟨g, hg, hξg⟩
        obtain ⟨_, ⟨ζ, hζA, hζg⟩⟩ := (Finset.mem_filter.mp hg).2
        have hlen_le : (List.ofFn f ++ t).length ≤ (List.ofFn g).length := by
          simp only [List.length_append, List.length_ofFn]
          omega
        have hpref : List.ofFn f ++ t <+: List.ofFn g := by
          rcases prefix_or_prefix_of_mem_wordCylinder hξt hξg with h1 | h2
          · exact h1
          · have heq := List.IsPrefix.eq_of_length h2 (le_antisymm h2.length_le hlen_le)
            rw [heq]
        exact Set.disjoint_left.mp hdisjA hζA (wordCylinder_subset_of_prefix hpref hζg)
      have hsub : B (m + 1) ∩ wordCylinder (List.ofFn f) ⊆
          wordCylinder (List.ofFn f) \ wordCylinder (List.ofFn f ++ t) := by
        intro ξ ⟨hξB, hξf⟩
        exact ⟨hξf, fun hξt ↦ Set.disjoint_left.mp hdisjB hξB hξt⟩
      have hsub_cyl : wordCylinder (List.ofFn f ++ t) ⊆ wordCylinder (List.ofFn f) :=
        wordCylinder_subset_of_prefix ⟨t, rfl⟩
      have hbal_t : (c : ℝ≥0∞) ^ M * μ (wordCylinder (List.ofFn f)) ≤
          μ (wordCylinder (List.ofFn f ++ t)) := by
        have hpow_le : (c : ℝ≥0∞) ^ M ≤ (c : ℝ≥0∞) ^ t.length := by
          rw [← ENNReal.coe_pow, ← ENNReal.coe_pow, ENNReal.coe_le_coe]
          exact pow_le_pow_of_le_one (le_of_lt hcpos) hcle1 htlen
        exact le_trans (by gcongr) (hpow (List.ofFn f) t)
      have hadd_eq : μ (wordCylinder (List.ofFn f) \ wordCylinder (List.ofFn f ++ t)) +
          μ (wordCylinder (List.ofFn f ++ t)) = μ (wordCylinder (List.ofFn f)) := by
        have hu := measure_union (μ := μ)
          (Set.disjoint_sdiff_left (s := wordCylinder (List.ofFn f ++ t))
            (t := wordCylinder (List.ofFn f)))
          (measurableSet_wordCylinder (List.ofFn f ++ t))
        rw [Set.sdiff_union_of_subset hsub_cyl] at hu
        exact hu.symm
      have hstep_le : μ (wordCylinder (List.ofFn f) \ wordCylinder (List.ofFn f ++ t)) +
          (c : ℝ≥0∞) ^ M * μ (wordCylinder (List.ofFn f)) ≤
          (q : ℝ≥0∞) * μ (wordCylinder (List.ofFn f)) +
          (c : ℝ≥0∞) ^ M * μ (wordCylinder (List.ofFn f)) := by
        calc
          μ (wordCylinder (List.ofFn f) \ wordCylinder (List.ofFn f ++ t)) +
              (c : ℝ≥0∞) ^ M * μ (wordCylinder (List.ofFn f))
              ≤ μ (wordCylinder (List.ofFn f) \ wordCylinder (List.ofFn f ++ t)) +
                  μ (wordCylinder (List.ofFn f ++ t)) := by gcongr
          _ = μ (wordCylinder (List.ofFn f)) := hadd_eq
          _ = ((q : ℝ≥0∞) + (c : ℝ≥0∞) ^ M) * μ (wordCylinder (List.ofFn f)) := by
                rw [hqadd, one_mul]
          _ = (q : ℝ≥0∞) * μ (wordCylinder (List.ofFn f)) +
                (c : ℝ≥0∞) ^ M * μ (wordCylinder (List.ofFn f)) := add_mul _ _ _
      have hne_top : (c : ℝ≥0∞) ^ M * μ (wordCylinder (List.ofFn f)) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) (measure_ne_top _ _)
      exact le_trans (measure_mono hsub)
        ((ENNReal.add_le_add_iff_right hne_top).mp hstep_le)
    · intro f _ g _ hne
      exact (hdisj_len _ hne).mono Set.inter_subset_right Set.inter_subset_right
    · intro f _
      exact (hBmeas (m + 1)).inter (measurableSet_wordCylinder _)
  have hbound : ∀ m, μ (A ∩ wordCylinder v₀) ≤ (q : ℝ≥0∞) ^ m * μ (wordCylinder v₀) := by
    intro m
    refine le_trans (measure_mono (hAsub m)) ?_
    induction m with
    | zero =>
      simp only [pow_zero, one_mul]
      refine measure_mono ?_
      intro ξ hξ
      rcases Set.mem_iUnion₂.mp hξ with ⟨f, hf, hξf⟩
      exact wordCylinder_subset_of_prefix (Finset.mem_filter.mp hf).2.1 hξf
    | succ m ih =>
      rw [pow_succ', mul_assoc]
      exact le_trans (hdecay m) (by gcongr)
  have htend : Tendsto (fun m : ℕ ↦ (q : ℝ≥0∞) ^ m * μ (wordCylinder v₀)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hqlt1)
      (Or.inr (measure_ne_top μ (wordCylinder v₀)))
  exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hbound)) zero_le

/-- For any finite full-support balanced measure `μ` and any word `w`, the set of ω-words
avoiding `w` as an infix has `μ`-measure `0`. -/
theorem measure_compl_infixLang_eq_zero [Finite X] [Nonempty X] (w : List X)
    [MeasurableSpace (ωSequence X)] [BorelSpace (ωSequence X)]
    {μ : Measure (ωSequence X)} [IsFiniteMeasure μ]
    (hbal : IsBalancedMeasure μ) (hsupp : μ.support = Set.univ) :
    μ (infixLang w)ᶜ.toSet = 0 := by
  have h0 := measure_eq_zero_of_uniform_escape X hbal hsupp
    (A := (infixLang w)ᶜ.toSet) (v₀ := []) (M := max w.length 1)
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (fun u _ ↦ ⟨w, le_max_left _ _, by
      rw [Set.disjoint_left]
      intro ξ hξc hξcyl
      obtain ⟨η, rfl⟩ := mem_wordCylinder_iff.mp hξcyl
      exact hξc (mem_infixLang_iff.mpr ⟨u, η, rfl⟩)⟩)
  simpa using h0

/-! ### Finite-monoid group kernel and the Master Dichotomy for regular ω-languages -/

/-- Two-sided congruence property of `na.BuchiCongruence`. -/
private lemma buchiCongruence_append {State : Type} (na : NA.Buchi State X)
    {u₁ u₂ v₁ v₂ : List X} (hu : na.BuchiCongruence.eq u₁ u₂)
    (hv : na.BuchiCongruence.eq v₁ v₂) :
    na.BuchiCongruence.eq (u₁ ++ v₁) (u₂ ++ v₂) := by
  intro s t
  constructor
  · constructor <;> intro h
    · obtain ⟨r, hr1, hr2⟩ := LTS.pairLang_split h
      exact LTS.pairLang_append ((hu s r).1.mp hr1) ((hv r t).1.mp hr2)
    · obtain ⟨r, hr1, hr2⟩ := LTS.pairLang_split h
      exact LTS.pairLang_append ((hu s r).1.mpr hr1) ((hv r t).1.mpr hr2)
  · constructor <;> intro h
    · obtain ⟨r, (⟨hr1, hr2⟩ | ⟨hr1, hr2⟩)⟩ := LTS.pairViaLang_split h
      · exact LTS.pairViaLang_append_pairLang ((hu s r).2.mp hr1) ((hv r t).1.mp hr2)
      · exact LTS.pairLang_append_pairViaLang ((hu s r).1.mp hr1) ((hv r t).2.mp hr2)
    · obtain ⟨r, (⟨hr1, hr2⟩ | ⟨hr1, hr2⟩)⟩ := LTS.pairViaLang_split h
      · exact LTS.pairViaLang_append_pairLang ((hu s r).2.mpr hr1) ((hv r t).1.mpr hr2)
      · exact LTS.pairLang_append_pairViaLang ((hu s r).1.mpr hr1) ((hv r t).2.mpr hr2)

/-- In a finite monoid `G`, if every element `g` satisfies `∃ u v, u * g * v = 1`, then every
element has a right inverse `g * h = 1`. -/
private lemma finite_monoid_exists_right_inv {G : Type*} [Monoid G] [Finite G]
    (hsimple : ∀ g : G, ∃ u v : G, u * g * v = 1) (g : G) :
    ∃ h : G, g * h = 1 := by
  have hpig : ∃ i j : ℕ, i < j ∧ g ^ i = g ^ j := by
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ g ^ n)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, heq⟩
    · exact ⟨j, i, hgt, heq.symm⟩
  obtain ⟨i, j, hij, heq⟩ := hpig
  let d : ℕ := j - i
  have hdpos : 0 < d := Nat.sub_pos_of_lt hij
  have hshift : ∀ n : ℕ, i ≤ n → g ^ (n + d) = g ^ n := by
    intro n hn
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
    calc
      g ^ (i + r + d) = g ^ (i + d + r) := by congr 1; omega
      _ = g ^ j * g ^ r := by rw [pow_add, Nat.add_sub_of_le (le_of_lt hij)]
      _ = g ^ i * g ^ r := by rw [← heq]
      _ = g ^ (i + r) := (pow_add g i r).symm
  have hshift_mul : ∀ m n : ℕ, i ≤ n → g ^ (n + m * d) = g ^ n := by
    intro m
    induction m with
    | zero => intro n _; simp
    | succ m ih =>
      intro n hn
      calc
        g ^ (n + (m + 1) * d) = g ^ ((n + m * d) + d) := by congr 1; ring
        _ = g ^ (n + m * d) := hshift (n + m * d) (le_trans hn (Nat.le_add_right _ _))
        _ = g ^ n := ih n hn
  let k : ℕ := (i + 1) * d
  have hkpos : 0 < k := Nat.mul_pos (Nat.succ_pos i) hdpos
  have hki : i ≤ k := by
    calc
      i ≤ i + 1 := Nat.le_succ i
      _ = (i + 1) * 1 := (mul_one _).symm
      _ ≤ (i + 1) * d := Nat.mul_le_mul_left _ hdpos
  let f : G := g ^ k
  have hfid : f * f = f := by
    dsimp only [f]
    rw [← pow_add]
    exact hshift_mul (i + 1) k hki
  obtain ⟨u, v, huv⟩ := hsimple f
  have hsurj : Function.Surjective (fun x : G ↦ u * x) := fun y ↦
    ⟨f * v * y, by dsimp only; rw [← mul_assoc, ← mul_assoc, huv, one_mul]⟩
  have hinj : Function.Injective (fun x : G ↦ u * x) :=
    Finite.injective_iff_surjective.mpr hsurj
  have hfv : f * v * u = 1 := hinj (by
    calc
      u * (f * v * u) = (u * f * v) * u := by simp only [mul_assoc]
      _ = 1 * u := by rw [huv]
      _ = u * 1 := by simp)
  have hf1 : f = 1 := by
    calc
      f = f * 1 := (mul_one f).symm
      _ = f * (f * v * u) := by rw [hfv]
      _ = (f * f) * (v * u) := by simp only [mul_assoc]
      _ = f * v * u := by rw [hfid, mul_assoc]
      _ = 1 := hfv
  refine ⟨g ^ (k - 1), ?_⟩
  rw [← pow_succ', Nat.sub_add_cancel hkpos]
  exact hf1

/-- **Master Dichotomy (Case B)**: If a regular ω-language `F` over a finite alphabet contains a
disjunctive ω-word, then there exists a finite word `v ∈ X*` such that `v · X^ω \ F` is meagre and
has `μ`-measure `0` for every finite full-support balanced measure `μ`. -/
theorem exists_wordCylinder_diff_isMeagre_and_measure_zero [Finite X] [Nonempty X]
    {F : ωLanguage X} (hF : F.IsRegular) (hdisj : ∃ ζ ∈ F, IsDisjunctive ζ) :
    ∃ v : List X,
      IsMeagre (wordCylinder v \ F.toSet) ∧
      ∀ [MeasurableSpace (ωSequence X)] [BorelSpace (ωSequence X)]
        (μ : Measure (ωSequence X)) [IsFiniteMeasure μ],
        IsBalancedMeasure μ → μ.support = Set.univ → μ (wordCylinder v \ F.toSet) = 0 := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  obtain ⟨ζ, hζF, hζdisj⟩ := hdisj
  obtain ⟨x_arb⟩ := ‹Nonempty X›
  have : Inhabited X := ⟨x_arb⟩
  obtain ⟨State, hfinState, na, rfl⟩ := hF
  -- Step 1: Apply infinite Ramsey to `ζ` under `na.BuchiCongruence` to obtain an idempotent `b`.
  let Q := Quotient na.BuchiCongruence.eq
  have hfinQ : Finite Q := NA.Buchi.buchiCongruence_fin_index
  let _ : Fintype Q := Fintype.ofFinite Q
  let qmul : Q → Q → Q := Quotient.lift₂ (fun u v ↦ ⟦u ++ v⟧)
    (fun _ _ _ _ hu hv ↦ Quotient.sound (buchiCongruence_append na hu hv))
  have hqmul_mk : ∀ u v : List X, qmul ⟦u⟧ ⟦v⟧ = ⟦u ++ v⟧ := fun _ _ ↦ rfl
  have hqmul_assoc : ∀ x y z : Q, qmul (qmul x y) z = qmul x (qmul y z) := by
    intro x y z
    induction x using Quotient.ind with
    | _ u =>
      induction y using Quotient.ind with
      | _ v =>
        induction z using Quotient.ind with
        | _ w =>
          change ⟦u ++ v ++ w⟧ = ⟦u ++ (v ++ w)⟧
          rw [List.append_assoc]
  let color (t : Finset ℕ) : Q :=
    if h : t.Nonempty then ⟦ζ.extract (t.min' h) (t.max' h)⟧ else ⟦[]⟧
  obtain ⟨b, ns, hns_inf, hcolor⟩ := infinite_graph_ramsey color
  obtain ⟨f, hf_mono, rfl⟩ := strictMono_of_infinite hns_inf
  have hextract_b : ∀ i j : ℕ, i < j → (⟦ζ.extract (f i) (f j)⟧ : Q) = b := by
    intro i j hij
    have hcard : ({f i, f j} : Finset ℕ).card = 2 := Finset.card_pair (ne_of_lt (hf_mono hij))
    have hsub : (↑({f i, f j} : Finset ℕ) : Set ℕ) ⊆ Set.range f := by
      intro x hx
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx
      · exact ⟨i, rfl⟩
      · rw [Finset.mem_singleton.mp hx]
        exact ⟨j, rfl⟩
    have hc := hcolor {f i, f j} hcard hsub
    have hne : ({f i, f j} : Finset ℕ).Nonempty := Finset.insert_nonempty _ _
    have hmin : ({f i, f j} : Finset ℕ).min' hne = f i := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
      · exact Finset.le_min' _ _ _ (fun y hy ↦ by
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact le_rfl
          · rw [Finset.mem_singleton.mp hy]
            exact le_of_lt (hf_mono hij))
    have hmax : ({f i, f j} : Finset ℕ).max' hne = f j := by
      apply le_antisymm
      · exact Finset.max'_le _ _ _ (fun y hy ↦ by
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact le_of_lt (hf_mono hij)
          · exact le_of_eq (Finset.mem_singleton.mp hy))
      · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simpa [color, hne, hmin, hmax] using hc
  let x₀ : List X := ζ.take (f 0)
  let a : Q := ⟦x₀⟧
  let w_e : List X := ζ.extract (f 0) (f 1)
  have hwe_class : (⟦w_e⟧ : Q) = b := hextract_b 0 1 zero_lt_one
  have hwe_pos : 0 < w_e.length := by
    rw [ωSequence.length_extract]
    exact Nat.sub_pos_of_lt (hf_mono zero_lt_one)
  have hb_idem : qmul b b = b := by
    calc
      qmul b b = qmul ⟦ζ.extract (f 0) (f 1)⟧ ⟦ζ.extract (f 1) (f 2)⟧ := by
        rw [hextract_b 0 1 zero_lt_one, hextract_b 1 2 one_lt_two]
      _ = ⟦ζ.extract (f 0) (f 1) ++ ζ.extract (f 1) (f 2)⟧ := rfl
      _ = ⟦ζ.extract (f 0) (f 2)⟧ := by
        rw [ωSequence.append_extract_extract (le_of_lt (hf_mono zero_lt_one))
          (le_of_lt (hf_mono one_lt_two))]
      _ = b := hextract_b 0 2 (by decide)
  have hqmul_b_left : ∀ x : Q, qmul b (qmul b x) = qmul b x := fun x ↦ by
    rw [← hqmul_assoc, hb_idem]
  -- Step 2: `na.buchiFamily (a, b) ≤ language na` by saturation.
  have hζ_fam : ζ ∈ na.buchiFamily (a, b) := by
    rw [NA.Buchi.mem_buchiFamily]
    refine ⟨x₀, (ζ.drop (f 0)).toSegs (fun k ↦ f k - f 0), rfl, fun k ↦ ?_, ?_⟩
    · rw [Language.mem_sub_one, ωSequence.toSegs_def, ωSequence.extract_drop]
      have h1 : f 0 + (f k - f 0) = f k := Nat.add_sub_of_le (hf_mono.monotone (Nat.zero_le k))
      have h2 : f 0 + (f (k + 1) - f 0) = f (k + 1) :=
        Nat.add_sub_of_le (hf_mono.monotone (Nat.zero_le (k + 1)))
      rw [h1, h2]
      refine ⟨hextract_b k (k + 1) (Nat.lt_succ_self k), ?_⟩
      intro hnil
      have hlen : (ζ.extract (f k) (f (k + 1))).length = 0 := by rw [hnil]; rfl
      rw [ωSequence.length_extract] at hlen
      have := hf_mono (Nat.lt_add_one k)
      omega
    · have hsm : StrictMono (fun k ↦ f k - f 0) := by
        intro i j hij
        dsimp only
        have hfi : f 0 ≤ f i := hf_mono.monotone (Nat.zero_le i)
        have hfij : f i < f j := hf_mono hij
        omega
      have h0 : f 0 - f 0 = 0 := Nat.sub_self _
      rw [ωSequence.strictMono_flatten hsm h0]
      exact ωSequence.append_take_drop (f 0) ζ
  have hfam_sub : na.buchiFamily (a, b) ≤ ωAcceptor.language na :=
    NA.Buchi.buchiFamily_saturation (na := na) (a, b) ⟨ζ, hζ_fam, hζF⟩
  -- Step 3: Build the finite group `G = { g : Q // qmul (qmul b g) b = g }` with identity `b`.
  have hsimple_Q : ∀ y : List X, ∃ p q : List X, qmul (qmul ⟦p⟧ ⟦y⟧) ⟦q⟧ = b := by
    intro y
    let pad : List X := List.replicate (f 0) x_arb
    have hmem := isDisjunctive_iff.mp hζdisj (pad ++ y)
    rw [mem_infixLang_iff] at hmem
    obtain ⟨u, η, heq⟩ := hmem
    let startPos : ℕ := u.length + pad.length
    have hstart_ge : f 0 ≤ startPos := by simp [startPos, pad]
    let k : ℕ := startPos + y.length + 1
    have hfk_ge : startPos + y.length < f k :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (hf_mono.id_le k)
    have hk_pos : 0 < k := Nat.succ_pos _
    have hsplit1 : ζ.extract (f 0) (f k) =
        ζ.extract (f 0) startPos ++ ζ.extract startPos (startPos + y.length) ++
        ζ.extract (startPos + y.length) (f k) := by
      rw [ωSequence.append_extract_extract hstart_ge (Nat.le_add_right _ _),
        ωSequence.append_extract_extract (le_trans hstart_ge (Nat.le_add_right _ _))
          (le_of_lt hfk_ge)]
    have hmid : ζ.extract startPos (startPos + y.length) = y := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        rw [ωSequence.get_extract (by omega), ← heq]
        have hlt : startPos + i < (u ++ (pad ++ y)).length := by
          simp only [List.length_append, startPos]
          omega
        rw [ωSequence.get_append_left _ _ _ hlt,
          List.getElem_append_right (by dsimp [startPos]; omega),
          List.getElem_append_right (by dsimp [startPos]; omega)]
        congr 1
        dsimp [startPos]
        omega
    refine ⟨ζ.extract (f 0) startPos, ζ.extract (startPos + y.length) (f k), ?_⟩
    calc
      qmul (qmul ⟦ζ.extract (f 0) startPos⟧ ⟦y⟧) ⟦ζ.extract (startPos + y.length) (f k)⟧
          = ⟦ζ.extract (f 0) startPos ++ y ++ ζ.extract (startPos + y.length) (f k)⟧ := rfl
      _ = ⟦ζ.extract (f 0) (f k)⟧ := by rw [hsplit1, hmid]
      _ = b := hextract_b 0 k hk_pos
  let G := { m : Q // qmul (qmul b m) b = m }
  let _ : Monoid G := {
    mul x y := ⟨qmul x.1 y.1, by
      calc
        qmul (qmul b (qmul x.1 y.1)) b = qmul (qmul b x.1) (qmul y.1 b) := by
          simp only [hqmul_assoc]
        _ = qmul (qmul b (qmul (qmul b x.1) b)) (qmul (qmul (qmul b y.1) b) b) := by
          rw [x.2, y.2]
        _ = qmul (qmul (qmul b x.1) b) (qmul (qmul b y.1) b) := by
          simp only [hqmul_assoc, hb_idem, hqmul_b_left]
        _ = qmul x.1 y.1 := by rw [x.2, y.2]⟩
    one := ⟨b, by rw [hb_idem, hb_idem]⟩
    mul_assoc x y z := Subtype.ext (hqmul_assoc x.1 y.1 z.1)
    one_mul x := Subtype.ext (by
      calc
        qmul b x.1 = qmul b (qmul (qmul b x.1) b) := by rw [x.2]
        _ = qmul (qmul b x.1) b := by simp only [← hqmul_assoc, hb_idem]
        _ = x.1 := x.2)
    mul_one x := Subtype.ext (by
      calc
        qmul x.1 b = qmul (qmul (qmul b x.1) b) b := by rw [x.2]
        _ = qmul (qmul b x.1) b := by simp only [hqmul_assoc, hb_idem]
        _ = x.1 := x.2)
  }
  have hfinG : Finite G := Subtype.finite
  have hG_simple : ∀ g : G, ∃ u v : G, u * g * v = 1 := by
    intro g
    obtain ⟨y, hy⟩ := Quotient.exists_rep g.1
    obtain ⟨p, q, hpq⟩ := hsimple_Q y
    let u : G := ⟨qmul (qmul b ⟦p⟧) b, by simp only [hqmul_assoc, hb_idem, hqmul_b_left]⟩
    let v : G := ⟨qmul (qmul b ⟦q⟧) b, by simp only [hqmul_assoc, hb_idem, hqmul_b_left]⟩
    refine ⟨u, v, Subtype.ext ?_⟩
    change qmul (qmul (qmul (qmul b ⟦p⟧) b) g.1) (qmul (qmul b ⟦q⟧) b) = b
    have hbg : qmul b g.1 = g.1 := by
      calc
        qmul b g.1 = qmul b (qmul (qmul b g.1) b) := by rw [g.2]
        _ = qmul (qmul b g.1) b := by simp only [← hqmul_assoc, hb_idem]
        _ = g.1 := g.2
    have hgb : qmul g.1 b = g.1 := by
      calc
        qmul g.1 b = qmul (qmul (qmul b g.1) b) b := by rw [g.2]
        _ = qmul (qmul b g.1) b := by simp only [hqmul_assoc, hb_idem]
        _ = g.1 := g.2
    calc
      qmul (qmul (qmul (qmul b ⟦p⟧) b) g.1) (qmul (qmul b ⟦q⟧) b)
          = qmul (qmul b ⟦p⟧) (qmul (qmul b g.1) (qmul (qmul b ⟦q⟧) b)) := by
            simp only [hqmul_assoc]
      _ = qmul (qmul b ⟦p⟧) (qmul g.1 (qmul (qmul b ⟦q⟧) b)) := by rw [hbg]
      _ = qmul (qmul b ⟦p⟧) (qmul (qmul g.1 b) (qmul ⟦q⟧ b)) := by
            simp only [hqmul_assoc]
      _ = qmul (qmul b ⟦p⟧) (qmul g.1 (qmul ⟦q⟧ b)) := by rw [hgb]
      _ = qmul b (qmul (qmul (qmul ⟦p⟧ ⟦y⟧) ⟦q⟧) b) := by
            rw [hy]
            simp only [hqmul_assoc]
      _ = b := by rw [hpq, hb_idem, hb_idem]
  have hinv_word : ∀ g : G, ∃ z : List X,
      qmul g.1 (⟦w_e ++ z ++ w_e⟧ : Q) = b := by
    intro g
    obtain ⟨h, hgh⟩ := finite_monoid_exists_right_inv hG_simple g
    obtain ⟨z, hz⟩ := Quotient.exists_rep h.1
    refine ⟨z, ?_⟩
    have hclass : (⟦w_e ++ z ++ w_e⟧ : Q) = h.1 := by
      rw [← hqmul_mk, ← hqmul_mk, hwe_class, hz]
      exact h.2
    rw [hclass]
    exact congrArg Subtype.val hgh
  choose invWord hinvWord using hinv_word
  let _ : Fintype G := Fintype.ofFinite G
  let M_max : ℕ :=
    (Finset.univ.sup fun g : G ↦ (w_e ++ w_e ++ invWord g ++ w_e ++ w_e).length) + 1
  have hMpos : 0 < M_max := Nat.succ_pos _
  -- Step 4: Define the open sets `O_N ⊆ wordCylinder (x₀ ++ w_e)`.
  let v₀ : List X := x₀ ++ w_e
  let IsGoodPos (η : ωSequence X) (p : ℕ) : Prop :=
    (⟦w_e ++ η.take p⟧ : Q) = b ∧ η.extract p (p + w_e.length) = w_e
  let O (N : ℕ) : Set (ωSequence X) :=
    { ξ | ∃ η : ωSequence X, v₀ ++ω η = ξ ∧ ∃ p > N, IsGoodPos η p }
  have hO_open : ∀ N, IsOpen (O N) := by
    intro N
    rw [ωSequence.isOpen_iff]
    intro ξ ⟨η, hη, p, hpN, hgood⟩
    refine ⟨v₀.length + (p + w_e.length), fun ζ ↦ ?_⟩
    have htake : ξ.take (v₀.length + (p + w_e.length)) = v₀ ++ η.take (p + w_e.length) := by
      rw [← hη, ωSequence.append_take]
    rw [htake, ωSequence.append_append_ωSequence]
    refine ⟨η.take (p + w_e.length) ++ω ζ, rfl, p, hpN, ?_, ?_⟩
    · have ht1 : (η.take (p + w_e.length) ++ω ζ).take p = η.take p := by
        have hle : p ≤ (η.take (p + w_e.length)).length := by simp
        rw [ωSequence.take_append_of_le_length p _ ζ hle, ωSequence.take_take,
          Nat.min_eq_right (Nat.le_add_right _ _)]
      rw [ht1]
      exact hgood.1
    · have hext : (η.take (p + w_e.length) ++ω ζ).extract p (p + w_e.length) =
          η.extract p (p + w_e.length) := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [ωSequence.length_extract] at hi1 hi2
          rw [ωSequence.get_extract (by omega), ωSequence.get_extract (by omega)]
          have hlt : p + i < (η.take (p + w_e.length)).length := by simp; omega
          rw [ωSequence.get_append_left _ _ _ hlt, ωSequence.take_get]
      rw [hext]
      exact hgood.2
  have hO_escape_long : ∀ (N : ℕ) (r : List X), N < r.length →
      ∃ t : List X, t.length ≤ M_max ∧ wordCylinder ((v₀ ++ r) ++ t) ⊆ O N := by
    intro N r hrN
    let g : G := ⟨qmul (qmul b ⟦r⟧) b, by simp only [hqmul_assoc, hb_idem, hqmul_b_left]⟩
    let pref_t : List X := w_e ++ w_e ++ invWord g ++ w_e
    let t : List X := pref_t ++ w_e
    have htlen : t.length ≤ M_max := by
      have hsup : t.length ≤
          Finset.univ.sup (fun g' : G ↦ (w_e ++ w_e ++ invWord g' ++ w_e ++ w_e).length) :=
        Finset.le_sup (f := fun g' : G ↦ (w_e ++ w_e ++ invWord g' ++ w_e ++ w_e).length)
          (Finset.mem_univ g)
      exact le_trans hsup (Nat.le_succ _)
    refine ⟨t, htlen, fun ξ hξ ↦ ?_⟩
    obtain ⟨ζ, rfl⟩ := mem_wordCylinder_iff.mp hξ
    rw [List.append_assoc, ωSequence.append_append_ωSequence]
    let η : ωSequence X := (r ++ t) ++ω ζ
    refine ⟨η, rfl, r.length + pref_t.length, by omega, ?_, ?_⟩
    · have htake : η.take (r.length + pref_t.length) = r ++ pref_t := by
        have hle : r.length + pref_t.length ≤ (r ++ t).length := by simp [t]
        rw [ωSequence.take_append_of_le_length _ (r ++ t) ζ hle]
        have heq_rt : r ++ t = (r ++ pref_t) ++ w_e := by simp [t, List.append_assoc]
        rw [heq_rt, show r.length + pref_t.length = (r ++ pref_t).length by simp,
          List.take_left]
      rw [htake]
      have hsplit : w_e ++ (r ++ pref_t) = (w_e ++ r ++ w_e) ++ (w_e ++ invWord g ++ w_e) := by
        simp [pref_t, List.append_assoc]
      rw [hsplit, ← hqmul_mk, ← hqmul_mk, ← hqmul_mk, hwe_class]
      exact hinvWord g
    · apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        rw [ωSequence.get_extract (by omega)]
        have hlt : r.length + pref_t.length + i < (r ++ t).length := by
          simp only [List.length_append, t]
          omega
        rw [ωSequence.get_append_left _ _ _ hlt]
        have heq_rt : r ++ t = (r ++ pref_t) ++ w_e := by simp [t, List.append_assoc]
        have hge : (r ++ pref_t).length ≤ r.length + pref_t.length + i := by simp
        simp only [heq_rt, List.getElem_append_right hge, List.length_append,
          Nat.add_sub_cancel_left]
  -- Step 5: `⋂ N, O N ⊆ language na`.
  have hInter_sub : (⋂ N : ℕ, O N) ⊆ (ωAcceptor.language na).toSet := by
    intro ξ hξ
    have hξ0 : ξ ∈ O 0 := Set.mem_iInter.mp hξ 0
    obtain ⟨η, hη, _⟩ := hξ0
    have hgood_all : ∀ N : ℕ, ∃ p > N, IsGoodPos η p := by
      intro N
      obtain ⟨η', hη', p, hpN, hgood⟩ := Set.mem_iInter.mp hξ N
      have heqη : η' = η := ωSequence.append_right_injective v₀ η' η (hη'.trans hη.symm)
      exact ⟨p, hpN, heqη ▸ hgood⟩
    let step (n : ℕ) : ℕ := Classical.choose (hgood_all n)
    have hstep_gt : ∀ n, n < step n := fun n ↦ (Classical.choose_spec (hgood_all n)).1
    have hstep_good : ∀ n, IsGoodPos η (step n) := fun n ↦
      (Classical.choose_spec (hgood_all n)).2
    let seq : ℕ → ℕ := Nat.rec (step 0) (fun _ prev ↦ step (prev + w_e.length))
    have hseq_good : ∀ k, IsGoodPos η (seq k) := by
      intro k
      cases k with
      | zero => exact hstep_good 0
      | succ k => exact hstep_good (seq k + w_e.length)
    have hseq_step : ∀ k, seq k + w_e.length < seq (k + 1) := fun k ↦
      hstep_gt (seq k + w_e.length)
    have hseq_le : ∀ k, k ≤ seq k := by
      intro k
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have := hseq_step k
        omega
    let seg : ωSequence (List X) := ωSequence.mk fun k ↦
      match k with
      | 0 => w_e ++ η.take (seq 0)
      | k + 1 => η.extract (seq k) (seq (k + 1))
    have hseg_pos : ∀ k, 0 < (seg k).length := by
      intro k
      cases k with
      | zero =>
        change 0 < (w_e ++ η.take (seq 0)).length
        rw [List.length_append]
        omega
      | succ k =>
        change 0 < (η.extract (seq k) (seq (k + 1))).length
        rw [ωSequence.length_extract]
        have := hseq_step k
        omega
    have hseg_class : ∀ k, seg k ∈ na.BuchiCongruence.eqvCls b - 1 := by
      intro k
      rw [Language.mem_sub_one]
      refine ⟨?_, List.length_pos_iff.mp (hseg_pos k)⟩
      cases k with
      | zero => exact (hseq_good 0).1
      | succ k =>
        change (⟦η.extract (seq k) (seq (k + 1))⟧ : Q) = b
        have hlt := hseq_step k
        have hstart : η.extract (seq k) (seq (k + 1)) =
            w_e ++ η.extract (seq k + w_e.length) (seq (k + 1)) := by
          have he := ωSequence.append_extract_extract (xs := η)
            (Nat.le_add_right (seq k) w_e.length) (le_of_lt hlt)
          rw [(hseq_good k).2] at he
          exact he.symm
        have hleft_b : qmul b ⟦η.extract (seq k) (seq (k + 1))⟧ =
            ⟦η.extract (seq k) (seq (k + 1))⟧ := by
          rw [hstart, ← hqmul_mk, hwe_class, ← hqmul_assoc, hb_idem]
        have hcat : w_e ++ η.take (seq (k + 1)) =
            (w_e ++ η.take (seq k)) ++ η.extract (seq k) (seq (k + 1)) := by
          rw [List.append_assoc, ← ωSequence.extract_eq_take, ← ωSequence.extract_eq_take,
            ωSequence.append_extract_extract (Nat.zero_le _) (by omega)]
        have hb2 : (⟦w_e ++ η.take (seq (k + 1))⟧ : Q) = b := (hseq_good (k + 1)).1
        rw [hcat, ← hqmul_mk, (hseq_good k).1, hleft_b] at hb2
        exact hb2
    have hcum : ∀ k, seg.cumLen (k + 1) = w_e.length + seq k := by
      intro k
      induction k with
      | zero =>
        rw [ωSequence.cumLen_succ, ωSequence.cumLen_zero, zero_add]
        change (w_e ++ η.take (seq 0)).length = w_e.length + seq 0
        simp
      | succ k ih =>
        rw [ωSequence.cumLen_succ, ih]
        change w_e.length + seq k + (η.extract (seq k) (seq (k + 1))).length =
          w_e.length + seq (k + 1)
        rw [ωSequence.length_extract (xs := η)]
        have hlt := hseq_step k
        have hle : seq k ≤ seq (k + 1) := by omega
        omega
    have htake_flat : ∀ k, (seg.take (k + 1)).flatten = w_e ++ η.take (seq k) := by
      intro k
      induction k with
      | zero =>
        rw [ωSequence.take_one]
        change (w_e ++ η.take (seq 0)) ++ [] = w_e ++ η.take (seq 0)
        simp
      | succ k ih =>
        rw [ωSequence.take_succ', List.flatten_append, List.flatten_singleton, ih,
          List.append_assoc]
        change w_e ++ (η.take (seq k) ++ η.extract (seq k) (seq (k + 1))) =
          w_e ++ η.take (seq (k + 1))
        rw [← ωSequence.extract_eq_take, ← ωSequence.extract_eq_take,
          ωSequence.append_extract_extract (Nat.zero_le _) (by have := hseq_step k; omega)]
    have hflat_eq : seg.flatten = w_e ++ω η := by
      ext n
      have hlt : n < seg.cumLen (n + 1) := by
        rw [hcum n]
        have := hseq_le n
        omega
      have htake_eq : seg.flatten.take (seg.cumLen (n + 1)) =
          (w_e ++ω η).take (seg.cumLen (n + 1)) := by
        rw [← ωSequence.flatten_take hseg_pos (n + 1), htake_flat n, hcum n,
          ωSequence.append_take]
      have hget := congrArg (fun l : List X ↦ l[n]?) htake_eq
      rw [List.getElem?_eq_getElem (by simp [hlt]), List.getElem?_eq_getElem (by simp [hlt]),
        ωSequence.take_get, ωSequence.take_get] at hget
      exact Option.some.inj hget
    have hmem_fam : ξ ∈ na.buchiFamily (a, b) := by
      rw [NA.Buchi.mem_buchiFamily]
      refine ⟨x₀, seg, rfl, hseg_class, ?_⟩
      rw [hflat_eq, ← ωSequence.append_append_ωSequence]
      exact hη
    exact hfam_sub hmem_fam
  -- Step 6: Conclude `wordCylinder v₀ \ language na` is both meagre and `μ`-null.
  refine ⟨v₀, ?_, ?_⟩
  · have hsub_union : wordCylinder v₀ \ (ωAcceptor.language na).toSet ⊆
        ⋃ N : ℕ, (wordCylinder v₀ \ O N) := by
      intro ξ ⟨hξv, hξnot⟩
      by_contra hnot
      simp only [mem_iUnion, Set.mem_sdiff, not_exists, not_and, not_not] at hnot
      exact hξnot (hInter_sub (Set.mem_iInter.mpr (fun N ↦ hnot N hξv)))
    refine (isMeagre_iUnion fun N ↦ ?_).mono hsub_union
    have hcl : IsClosed (wordCylinder v₀ \ O N) :=
      (isClosed_wordCylinder v₀).sdiff (hO_open N)
    refine IsNowhereDense.isMeagre ?_
    rw [hcl.isNowhereDense_iff]
    ext ξ
    simp only [mem_interior_iff_mem_nhds, mem_empty_iff_false, iff_false]
    intro hnhds
    obtain ⟨U, hUsub, hUopen, hξU⟩ := mem_nhds_iff.mp hnhds
    obtain ⟨ys, n, hξc, hysub⟩ := ωSequence.nhds_cylinders hξU hUopen
    have hcyl_sub : wordCylinder (ys.take n) ⊆ wordCylinder v₀ \ O N := by
      intro ζ hζ
      apply hUsub
      apply hysub
      rw [ωSequence.cylinder_eq_prepend_range]
      exact mem_wordCylinder_iff.mp hζ
    have hξv : ξ ∈ wordCylinder v₀ := (hUsub hξU).1
    have hξy : ξ ∈ wordCylinder (ys.take n) := by
      rw [wordCylinder_eq_cylinder (append_mem_wordCylinder (ys.take n) (ys.drop n))]
      simpa [ωSequence.append_take_drop] using hξc
    let u : List X := ξ.take (max n v₀.length)
    have hv_pref : v₀ <+: u := by
      rw [← mem_wordCylinder_iff_take.mp hξv]
      exact ωSequence.take_prefix_take_left _ _ _ (le_max_right _ _)
    have hy_pref : ys.take n <+: u := by
      rw [← mem_wordCylinder_iff_take.mp hξy]
      exact ωSequence.take_prefix_take_left _ _ _ (by simp)
    obtain ⟨r, hr⟩ := hv_pref
    let r' : List X := r ++ List.replicate (N + 1) x_arb
    have hr'N : N < r'.length := by simp [r']; omega
    obtain ⟨t, _, htO⟩ := hO_escape_long N r' hr'N
    obtain ⟨ζ, hζ⟩ := wordCylinder_nonempty (X := X) ((v₀ ++ r') ++ t)
    have hζO : ζ ∈ O N := htO hζ
    have hu_pref : u <+: (v₀ ++ r') ++ t := by
      rw [← hr]
      refine ⟨List.replicate (N + 1) x_arb ++ t, ?_⟩
      simp [r', List.append_assoc]
    have hζnotO : ζ ∉ O N :=
      (hcyl_sub (wordCylinder_subset_of_prefix (hy_pref.trans hu_pref) hζ)).2
    exact hζnotO hζO
  · intro _ _ μ _ hbal hsupp
    have hsub_union : wordCylinder v₀ \ (ωAcceptor.language na).toSet ⊆
        ⋃ N : ℕ, (wordCylinder v₀ \ O N) := by
      intro ξ ⟨hξv, hξnot⟩
      by_contra hnot
      simp only [mem_iUnion, Set.mem_sdiff, not_exists, not_and, not_not] at hnot
      exact hξnot (hInter_sub (Set.mem_iInter.mpr (fun N ↦ hnot N hξv)))
    refine measure_mono_null hsub_union (measure_iUnion_null fun N ↦ ?_)
    have hcover : wordCylinder v₀ \ O N ⊆
        ⋃ s : Fin (N + 1) → X, (wordCylinder v₀ \ O N) ∩ wordCylinder (v₀ ++ List.ofFn s) := by
      intro ξ ⟨hξv, hξnotO⟩
      obtain ⟨η, rfl⟩ := mem_wordCylinder_iff.mp hξv
      refine Set.mem_iUnion.mpr ⟨fun i : Fin (N + 1) ↦ η i.1, ⟨⟨hξv, hξnotO⟩, ?_⟩⟩
      rw [mem_wordCylinder_iff_take, List.length_append, List.length_ofFn, ← ωSequence.append_take]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        rw [List.getElem_ofFn, ωSequence.take_get]
    refine measure_mono_null hcover (measure_iUnion_null fun s ↦ ?_)
    refine measure_eq_zero_of_uniform_escape X hbal hsupp hMpos (fun u hu ↦ ?_)
    obtain ⟨q, rfl⟩ := hu
    have hlen : N < (List.ofFn s ++ q).length := by simp
    obtain ⟨t, htlen, htO⟩ := hO_escape_long N (List.ofFn s ++ q) hlen
    refine ⟨t, htlen, ?_⟩
    rw [Set.disjoint_left]
    intro ξ ⟨_, hξnotO⟩ hξcyl
    have hcyl_eq : (v₀ ++ List.ofFn s ++ q) ++ t = (v₀ ++ (List.ofFn s ++ q)) ++ t := by
      simp [List.append_assoc]
    exact hξnotO (htO (hcyl_eq ▸ hξcyl))

/-! ### Theorem 3 (`th.MCreg`) and Equation (1) (`eq.R0`) -/

/-- The union `R_0` of all regular ω-languages of first Baire category (`main.tex:206-213`). -/
def regMeagreUnion (X : Type*) : ωLanguage X :=
  ⨆ F ∈ { F : ωLanguage X | F.IsRegular ∧ IsMeagre F.toSet }, F

/-- Every ω-word in `⋃_{w ∈ X*} (X^ω \ X* · w · X^ω)` is non-disjunctive, and vice versa. -/
theorem mem_iUnion_compl_infixLang_iff_not_isDisjunctive {ξ : ωSequence X} :
    ξ ∈ (⨆ w : List X, (infixLang w)ᶜ) ↔ ¬ IsDisjunctive ξ := by
  simp only [ωLanguage.mem_iSup, ωLanguage.mem_compl, isDisjunctive_iff, not_forall]

/-- **Theorem 3 (`th.MCreg`, Theorem 3 of Staiger 1998)**: For a regular ω-language `F ⊆ X^ω`
over a finite alphabet `X` (`|X| ≥ 2`), the following four conditions are equivalent:
1. No `ζ ∈ F` is a disjunctive ω-word.
2. `F` is of first Baire category (`IsMeagre`).
3. For every finite balanced measure `μ` with `supp(μ) = X^ω`, `μ(F) = 0`.
4. There exists a finite balanced measure `μ` with `supp(μ) = X^ω` such that `μ(F) = 0`. -/
theorem measure_category_regular_tfae [Finite X] [Nontrivial X]
    {F : ωLanguage X} (hF : F.IsRegular)
    [MeasurableSpace (ωSequence X)] [BorelSpace (ωSequence X)] :
    List.TFAE [
      ∀ ζ ∈ F, ¬ IsDisjunctive ζ,
      IsMeagre F.toSet,
      ∀ (μ : Measure (ωSequence X)),
        IsFiniteMeasure μ → μ.support = Set.univ → IsBalancedMeasure μ → μ F.toSet = 0,
      ∃ (μ : Measure (ωSequence X)),
        IsFiniteMeasure μ ∧ μ.support = Set.univ ∧ IsBalancedMeasure μ ∧ μ F.toSet = 0
    ] := by
  let _ : Fintype X := Fintype.ofFinite X
  have : BaireSpace (ωSequence X) := baireSpace_omegaSequence
  tfae_have 1 → 2 := by
    intro hnodisj
    have hsub : F.toSet ⊆ ⋃ w : List X, (infixLang w)ᶜ.toSet := by
      intro ξ hξF
      have hnd : ¬ IsDisjunctive ξ := hnodisj ξ hξF
      rw [isDisjunctive_iff] at hnd
      push Not at hnd
      obtain ⟨w, hw⟩ := hnd
      exact Set.mem_iUnion.mpr ⟨w, hw⟩
    exact (isMeagre_iUnion fun w ↦ (isNowhereDense_compl_infixLang w).isMeagre).mono hsub
  tfae_have 1 → 3 := by
    intro hnodisj μ hfin hsupp hbal
    have hsub : F.toSet ⊆ ⋃ w : List X, (infixLang w)ᶜ.toSet := by
      intro ξ hξF
      have hnd : ¬ IsDisjunctive ξ := hnodisj ξ hξF
      rw [isDisjunctive_iff] at hnd
      push Not at hnd
      obtain ⟨w, hw⟩ := hnd
      exact Set.mem_iUnion.mpr ⟨w, hw⟩
    exact measure_mono_null hsub
      (measure_iUnion_null fun w ↦ measure_compl_infixLang_eq_zero w hbal hsupp)
  tfae_have 3 → 4 := by
    intro hall
    refine ⟨equidistMeasure X, isFiniteMeasure_equidistMeasure X,
      support_equidistMeasure X, isBalancedMeasure_equidistMeasure X, ?_⟩
    exact hall (equidistMeasure X) (isFiniteMeasure_equidistMeasure X)
      (support_equidistMeasure X) (isBalancedMeasure_equidistMeasure X)
  tfae_have 2 → 1 := by
    intro hmeagre ζ hζF hζdisj
    obtain ⟨v, hdiff_meagre, _⟩ :=
      exists_wordCylinder_diff_isMeagre_and_measure_zero hF ⟨ζ, hζF, hζdisj⟩
    have hsub : wordCylinder v ⊆ (wordCylinder v \ F.toSet) ∪ F.toSet := by
      intro ξ hξ
      by_cases hξF : ξ ∈ F.toSet
      · exact Or.inr hξF
      · exact Or.inl ⟨hξ, hξF⟩
    exact not_isMeagre_of_isOpen (isOpen_wordCylinder v) (wordCylinder_nonempty v)
      ((hdiff_meagre.union hmeagre).mono hsub)
  tfae_have 4 → 1 := by
    rintro ⟨μ, hfin, hsupp, hbal, hzero⟩ ζ hζF hζdisj
    obtain ⟨v, _, hdiff_zero⟩ :=
      exists_wordCylinder_diff_isMeagre_and_measure_zero hF ⟨ζ, hζF, hζdisj⟩
    have hsub : wordCylinder v ⊆ (wordCylinder v \ F.toSet) ∪ F.toSet := by
      intro ξ hξ
      by_cases hξF : ξ ∈ F.toSet
      · exact Or.inr hξF
      · exact Or.inl ⟨hξ, hξF⟩
    have hv0 : μ (wordCylinder v) = 0 := by
      have hle : μ (wordCylinder v) ≤ μ (wordCylinder v \ F.toSet) + μ F.toSet :=
        le_trans (measure_mono hsub) (measure_union_le _ _)
      rw [hdiff_zero μ hbal hsupp, hzero, add_zero] at hle
      exact le_antisymm hle zero_le
    have hvpos : 0 < μ (wordCylinder v) :=
      (measure_support_eq_univ_iff_wordCylinder_pos X μ).mp hsupp v
    exact (ne_of_gt hvpos) hv0
  tfae_finish

/-- **Equation (1) (`eq.R0`, Korollar 8 of Staiger 1976)**: The union `R_0` of all regular
ω-languages of first Baire category equals `⋃_{w ∈ X*} (X^ω \ X* · w · X^ω)`. -/
theorem regMeagreUnion_eq_iUnion_compl_infix [Finite X] [Nontrivial X] :
    regMeagreUnion X = ⨆ w : List X, (infixLang w)ᶜ := by
  let _ : MeasurableSpace (ωSequence X) := borel (ωSequence X)
  have : BorelSpace (ωSequence X) := ⟨rfl⟩
  apply ωLanguage.mem_ext
  intro ξ
  rw [regMeagreUnion, ωLanguage.mem_iSup, ωLanguage.mem_iSup]
  constructor
  · rintro ⟨F, hF⟩
    rw [ωLanguage.mem_iSup] at hF
    obtain ⟨⟨hFreg, hFmeagre⟩, hξF⟩ := hF
    have hnodisj := ((measure_category_regular_tfae hFreg).out 2 1).mp hFmeagre
    have hnd : ¬ IsDisjunctive ξ := hnodisj ξ hξF
    rw [isDisjunctive_iff] at hnd
    push Not at hnd
    obtain ⟨w, hw⟩ := hnd
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    refine ⟨(infixLang w)ᶜ, ?_⟩
    rw [ωLanguage.mem_iSup]
    exact ⟨⟨isRegular_compl (isRegular_infixLang w),
      (isNowhereDense_compl_infixLang w).isMeagre⟩, hw⟩

/-- `ξ ∈ R_0` iff `ξ` is not disjunctive. -/
theorem mem_regMeagreUnion_iff_not_isDisjunctive [Finite X] [Nontrivial X]
    {ξ : ωSequence X} : ξ ∈ regMeagreUnion X ↔ ¬ IsDisjunctive ξ := by
  rw [regMeagreUnion_eq_iUnion_compl_infix, mem_iUnion_compl_infixLang_iff_not_isDisjunctive]

/-- `R_0` is of first Baire category (meagre). -/
theorem isMeagre_regMeagreUnion [Finite X] [Nontrivial X] :
    IsMeagre (regMeagreUnion X).toSet := by
  rw [regMeagreUnion_eq_iUnion_compl_infix, ωLanguage.iSup_def, ωLanguage.toSet_ofSet]
  exact isMeagre_iUnion fun w ↦ (isNowhereDense_compl_infixLang w).isMeagre

/-- Every ultimately periodic ω-word lies in `R_0` (`Ult ⊆ R_0`). -/
theorem ultimatelyPeriodic_le_regMeagreUnion [Finite X] [Nontrivial X] :
    ultimatelyPeriodic X ≤ regMeagreUnion X := by
  intro ξ hξ
  exact mem_regMeagreUnion_iff_not_isDisjunctive.mpr
    (IsUltimatelyPeriodic.not_isDisjunctive (mem_ultimatelyPeriodic_iff.mp hξ))

end Papers.arxiv_2505_18626
