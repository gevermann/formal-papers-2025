module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cordiano, Matin Jafarian, Bart De
   Schutter, "Uncertainty Partitioning with Probabilistic Feasibility and Performance Guarantees
   for Chance-Constrained Optimization", arXiv:2505.20927, https://arxiv.org/abs/2505.20927.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Probability.Concentration.EmpiricalL1
import Mathlib.Probability.Independence.Basic

/-!
# Uncertainty Partitioning and Probabilistic Feasibility for Chance-Constrained Optimization

Formalization of the chance-constrained program $\mathrm{CP}_\varepsilon$, uncertainty-partitioning
approximation $\mathrm{PP}_\varepsilon$, uniform subset probability concentration, a priori
probabilistic feasibility guarantee, and relaxed-problem outer inclusion $\mathrm{RP}_\varepsilon$,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_20927.minConstraint`, `Papers.arxiv_2505_20927.maxConstraint`,
  `Papers.arxiv_2505_20927.chanceExpectedCost`, `Papers.arxiv_2505_20927.chanceFeasibleSet`,
  `Papers.arxiv_2505_20927.chanceOptVal`: problem $\mathrm{CP}_\varepsilon$.
- `Papers.arxiv_2505_20927.IsUncertaintyPartition`, `Papers.arxiv_2505_20927.sampleCellIndices`,
  `Papers.arxiv_2505_20927.empiricalCellProb`, `Papers.arxiv_2505_20927.sampleCellMean`,
  `Papers.arxiv_2505_20927.partitionObj`, `Papers.arxiv_2505_20927.IsCellRobustSatisfied`,
  `Papers.arxiv_2505_20927.partitionFeasibleSet`, `Papers.arxiv_2505_20927.partitionOptVal`:
  uncertainty partitions and $\mathrm{PP}_\varepsilon$.
- `Papers.arxiv_2505_20927.HasSampleComplexity`, `Papers.arxiv_2505_20927.maxSubsetProbError`,
  `Papers.arxiv_2505_20927.uniform_subset_prob_concentration`: uniform subset concentration.
- `Papers.arxiv_2505_20927.probabilistic_feasibility`,
  `Papers.arxiv_2505_20927.IsRelaxationBound`,
  `Papers.arxiv_2505_20927.lipschitzRelaxationBound`,
  `Papers.arxiv_2505_20927.relaxedFeasibleSet`, `Papers.arxiv_2505_20927.relaxedOptVal`,
  `Papers.arxiv_2505_20927.probabilistic_feasibility_and_relaxation_inclusion`,
  `Papers.arxiv_2505_20927.IsMultiRelaxationBound`,
  `Papers.arxiv_2505_20927.multiRelaxedFeasibleSet`,
  `Papers.arxiv_2505_20927.multiRelaxedOptVal`,
  `Papers.arxiv_2505_20927.probabilistic_feasibility_and_multiRelaxation_inclusion`,
  `Papers.arxiv_2505_20927.exists_euclidean_partition_feasibility_witness`: probabilistic
  feasibility, relaxed problem $\mathrm{RP}_\varepsilon$, sandwich inclusion, and 2D Euclidean
  non-vacuity witness.

## Source correspondence

- `root.tex`:
  - Section II.B (`\label{sec:prob}`, `\eqref{eq:g}`, `\eqref{eq:cc}`, Footnote 1):
    `minConstraint`, `maxConstraint`, `chanceExpectedCost`, `chanceFeasibleSet`, `chanceOptVal`.
  - Section III.A (`\label{sec:partition}`, Assumptions 1–2 `\label{ass:iid}`,
    `\eqref{eq:hthetaj}`–`\eqref{eq:feas_set_pp}`, Footnote 2):
    `IsUncertaintyPartition`, `sampleCellIndices`, `empiricalCellProb`, `sampleCellMean`,
    `partitionObj`, `IsCellRobustSatisfied`, `partitionFeasibleSet`, `partitionOptVal`.
  - Section III.B & Appendix A (Assumption 3 `\label{ass:uniform:M}`, Lemma 1
    `\label{lemma:uniform}`): `HasSampleComplexity`, `maxSubsetProbError`,
    `uniform_subset_prob_concentration`.
  - Section IV.A (Theorem 1 `\label{th:feas_prob}`): `probabilistic_feasibility`.
  - Section IV.B & Appendix B (`\eqref{eq:feas_set_rp}`, `\eqref{eq:gamma}`, Lemma 2
    `\label{lemma:inclusion}`): `IsRelaxationBound`, `lipschitzRelaxationBound`,
    `relaxedFeasibleSet`, `relaxedOptVal`, `probabilistic_feasibility_and_relaxation_inclusion`,
    `IsMultiRelaxationBound`, `multiRelaxedFeasibleSet`, `multiRelaxedOptVal`,
    `probabilistic_feasibility_and_multiRelaxation_inclusion`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_20927

/-! ### 1. Chance-constrained optimization problem $\mathrm{CP}_\varepsilon$ (Section II.B) -/

section ChanceProblem

variable {X Y : Type*}

/-- Pointwise minimum constraint $g(x, \theta) = \min_{h \in \mathrm{Fin}\,Z} g_h(x, \theta)$. -/
def minConstraint {Z : ℕ} [NeZero Z] (g : Fin Z → X → Y → ℝ) (x : X) (θ : Y) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun h ↦ g h x θ)

/-- Definitional equation for `minConstraint`. -/
theorem minConstraint_def {Z : ℕ} [NeZero Z] (g : Fin Z → X → Y → ℝ) (x : X) (θ : Y) :
    minConstraint g x θ = Finset.univ.inf' Finset.univ_nonempty (fun h ↦ g h x θ) := rfl

/-- Disjunctive nonpositivity characterization of `minConstraint`. -/
@[simp, grind =]
theorem minConstraint_le_zero_iff {Z : ℕ} [NeZero Z] (g : Fin Z → X → Y → ℝ) (x : X) (θ : Y) :
    minConstraint g x θ ≤ 0 ↔ ∃ h : Fin Z, g h x θ ≤ 0 := by
  simp [minConstraint_def, Finset.inf'_le_iff]

/-- Each branch `g h x θ` bounds `minConstraint g x θ` from above. -/
theorem minConstraint_le {Z : ℕ} [NeZero Z] (g : Fin Z → X → Y → ℝ) (h : Fin Z) (x : X) (θ : Y) :
    minConstraint g x θ ≤ g h x θ :=
  Finset.inf'_le (fun k ↦ g k x θ) (Finset.mem_univ h)

/-- Measurability of `θ ↦ minConstraint g x θ` when every branch `g h x` is measurable. -/
@[fun_prop]
theorem measurable_minConstraint {Z : ℕ} [NeZero Z] [MeasurableSpace Y]
    {g : Fin Z → X → Y → ℝ} {x : X} (hg : ∀ h : Fin Z, Measurable (g h x)) :
    Measurable (minConstraint g x) := by
  have hfin : ∀ (s : Finset (Fin Z)) (hs : s.Nonempty),
      Measurable (fun θ ↦ s.inf' hs (fun h ↦ g h x θ)) := fun s hs ↦ by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton h => simpa using hg h
    | cons h t hnotmem ht ih =>
      have heq : (fun θ ↦ (t.cons h hnotmem).inf' (t.cons_nonempty hnotmem) (fun k ↦ g k x θ)) =
          fun θ ↦ g h x θ ⊓ t.inf' ht (fun k ↦ g k x θ) := funext fun _ ↦ Finset.inf'_cons ht _
      exact heq ▸ (hg h).inf ih
  exact hfin Finset.univ Finset.univ_nonempty

/-- Measurability of `{θ | minConstraint g x θ ≤ 0}` when every branch `g h x` is measurable. -/
theorem measurableSet_minConstraint_le_zero {Z : ℕ} [NeZero Z] [MeasurableSpace Y]
    {g : Fin Z → X → Y → ℝ} {x : X} (hg : ∀ h : Fin Z, Measurable (g h x)) :
    MeasurableSet {θ | minConstraint g x θ ≤ 0} :=
  (measurable_minConstraint hg) measurableSet_Iic

/-- Pointwise maximum $g_h(x, \theta) = \max_{l \in \mathrm{Fin}\,L} g_{h,l}(x, \theta)$ encoding a
conjunction of scalar constraints. -/
def maxConstraint {L : ℕ} [NeZero L] (gm : Fin L → X → Y → ℝ) (x : X) (θ : Y) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun l ↦ gm l x θ)

/-- Definitional equation for `maxConstraint`. -/
theorem maxConstraint_def {L : ℕ} [NeZero L] (gm : Fin L → X → Y → ℝ) (x : X) (θ : Y) :
    maxConstraint gm x θ = Finset.univ.sup' Finset.univ_nonempty (fun l ↦ gm l x θ) := rfl

/-- Conjunctive nonpositivity characterization of `maxConstraint`. -/
@[simp, grind =]
theorem maxConstraint_le_zero_iff {L : ℕ} [NeZero L] (gm : Fin L → X → Y → ℝ) (x : X) (θ : Y) :
    maxConstraint gm x θ ≤ 0 ↔ ∀ l : Fin L, gm l x θ ≤ 0 := by
  simp [maxConstraint_def, Finset.sup'_le_iff]

/-- Measurability of `θ ↦ maxConstraint gm x θ` when every component `gm l x` is measurable. -/
@[fun_prop]
theorem measurable_maxConstraint {L : ℕ} [NeZero L] [MeasurableSpace Y]
    {gm : Fin L → X → Y → ℝ} {x : X} (hgm : ∀ l : Fin L, Measurable (gm l x)) :
    Measurable (maxConstraint gm x) := by
  have hfin : ∀ (s : Finset (Fin L)) (hs : s.Nonempty),
      Measurable (fun θ ↦ s.sup' hs (fun l ↦ gm l x θ)) := fun s hs ↦ by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton l => simpa using hgm l
    | cons l t hnotmem ht ih =>
      have heq : (fun θ ↦ (t.cons l hnotmem).sup' (t.cons_nonempty hnotmem) (fun k ↦ gm k x θ)) =
          fun θ ↦ gm l x θ ⊔ t.sup' ht (fun k ↦ gm k x θ) := funext fun _ ↦ Finset.sup'_cons ht _
      exact heq ▸ (hgm l).sup ih
  exact hfin Finset.univ Finset.univ_nonempty

/-- Disjunction-of-conjunctions bridge for `minConstraint` composed with `maxConstraint`. -/
theorem minConstraint_maxConstraint_le_zero_iff {Z : ℕ} [NeZero Z] {L : Fin Z → ℕ}
    [∀ h, NeZero (L h)] (gm : ∀ h : Fin Z, Fin (L h) → X → Y → ℝ) (x : X) (θ : Y) :
    minConstraint (fun h ↦ maxConstraint (gm h)) x θ ≤ 0 ↔
      ∃ h : Fin Z, ∀ l : Fin (L h), gm h l x θ ≤ 0 := by simp

section MeasureDefs

variable [MeasurableSpace Y] (P : Measure Y) (𝒳 : Set X)

/-- Expected cost $\mathbb{E}[J(x, \theta)] = \int J(x, \theta)\,\mathrm{d}P(\theta)$. -/
def chanceExpectedCost (J : X → Y → ℝ) (x : X) : ℝ := ∫ θ, J x θ ∂P

/-- Definitional equation for `chanceExpectedCost`. -/
theorem chanceExpectedCost_def (J : X → Y → ℝ) (x : X) :
    chanceExpectedCost P J x = ∫ θ, J x θ ∂P := rfl

/-- Nonnegativity of `chanceExpectedCost` when `J x` is almost everywhere nonnegative. -/
theorem chanceExpectedCost_nonneg {J : X → Y → ℝ} {x : X} (hJ : ∀ᵐ θ ∂P, 0 ≤ J x θ) :
    0 ≤ chanceExpectedCost P J x := integral_nonneg_of_ae hJ

/-- Feasible set $\mathcal{F}_{\mathrm{CP}_\varepsilon}$ of the chance-constrained program. -/
def chanceFeasibleSet (g : X → Y → ℝ) (ε : ℝ) : Set X :=
  {x ∈ 𝒳 | 1 - ε ≤ P.real {θ | g x θ ≤ 0}}

/-- Definitional equation for `chanceFeasibleSet`. -/
theorem chanceFeasibleSet_def (g : X → Y → ℝ) (ε : ℝ) :
    chanceFeasibleSet P 𝒳 g ε = {x ∈ 𝒳 | 1 - ε ≤ P.real {θ | g x θ ≤ 0}} := rfl

/-- Membership characterization for `chanceFeasibleSet`. -/
@[simp, grind =]
theorem mem_chanceFeasibleSet_iff (g : X → Y → ℝ) (ε : ℝ) (x : X) :
    x ∈ chanceFeasibleSet P 𝒳 g ε ↔ x ∈ 𝒳 ∧ 1 - ε ≤ P.real {θ | g x θ ≤ 0} := Iff.rfl

/-- Every chance-feasible point belongs to `𝒳`. -/
theorem chanceFeasibleSet_subset (g : X → Y → ℝ) (ε : ℝ) : chanceFeasibleSet P 𝒳 g ε ⊆ 𝒳 :=
  fun _ hx ↦ hx.1

/-- Disjunctive characterization of `chanceFeasibleSet` for `minConstraint g`. -/
theorem mem_chanceFeasibleSet_minConstraint_iff {Z : ℕ} [NeZero Z] (g : Fin Z → X → Y → ℝ)
    (ε : ℝ) (x : X) :
    x ∈ chanceFeasibleSet P 𝒳 (minConstraint g) ε ↔
      x ∈ 𝒳 ∧ 1 - ε ≤ P.real {θ | ∃ h : Fin Z, g h x θ ≤ 0} := by
  simp only [mem_chanceFeasibleSet_iff, minConstraint_le_zero_iff]

/-- Relaxing the risk level from `ε₁` to `ε₂ ≥ ε₁` enlarges `chanceFeasibleSet`. -/
theorem chanceFeasibleSet_mono (g : X → Y → ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    chanceFeasibleSet P 𝒳 g ε₁ ⊆ chanceFeasibleSet P 𝒳 g ε₂ :=
  fun _ ⟨hx, hprob⟩ ↦ ⟨hx, by linarith⟩

/-- Optimal value $J^\star_{\mathrm{CP}_\varepsilon}$ of the chance-constrained program. -/
def chanceOptVal (J g : X → Y → ℝ) (ε : ℝ) : ℝ :=
  sInf (chanceExpectedCost P J '' chanceFeasibleSet P 𝒳 g ε)

/-- Definitional equation for `chanceOptVal`. -/
theorem chanceOptVal_def (J g : X → Y → ℝ) (ε : ℝ) :
    chanceOptVal P 𝒳 J g ε = sInf (chanceExpectedCost P J '' chanceFeasibleSet P 𝒳 g ε) := rfl

/-- Nonnegativity of `chanceOptVal` when `J` is almost everywhere nonnegative on `𝒳`. -/
theorem chanceOptVal_nonneg {J : X → Y → ℝ} (g : X → Y → ℝ) (ε : ℝ)
    (hJ : ∀ x ∈ 𝒳, ∀ᵐ θ ∂P, 0 ≤ J x θ) : 0 ≤ chanceOptVal P 𝒳 J g ε := by
  rw [chanceOptVal_def]; refine Real.sInf_nonneg ?_
  rintro _ ⟨x, hx, rfl⟩; exact chanceExpectedCost_nonneg P (hJ x hx.1)

/-- Increasing the risk tolerance `ε` decreases or preserves `chanceOptVal`. -/
theorem chanceOptVal_anti (J g : X → Y → ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (hne : (chanceFeasibleSet P 𝒳 g ε₁).Nonempty)
    (hbdd : BddBelow (chanceExpectedCost P J '' chanceFeasibleSet P 𝒳 g ε₂)) :
    chanceOptVal P 𝒳 J g ε₂ ≤ chanceOptVal P 𝒳 J g ε₁ :=
  csInf_le_csInf hbdd (hne.image _) (Set.image_mono (chanceFeasibleSet_mono P 𝒳 g hε))

end MeasureDefs

end ChanceProblem

/-! ### 2. Uncertainty partitioning & partition-based problem $\mathrm{PP}_\varepsilon$ -/

section UncertaintyPartition

/-- Measurable partition `Dcell : Fin K → Set Y` of an over-approximating uncertainty domain `D`
containing the full-measure support `Θ` of `P`, with nonempty measurable cells whose pairwise
intersections have `P`-measure zero. -/
structure IsUncertaintyPartition {K : ℕ} {Y : Type*} [MeasurableSpace Y] (P : Measure Y)
    (Θ D : Set Y) (Dcell : Fin K → Set Y) : Prop where
  subset_overapprox : Θ ⊆ D
  measure_compl_support : P Θᶜ = 0
  cell_nonempty : ∀ j : Fin K, (Dcell j).Nonempty
  cell_measurable : ∀ j : Fin K, MeasurableSet (Dcell j)
  ae_disjoint : ∀ i j : Fin K, i ≠ j → P (Dcell i ∩ Dcell j) = 0
  iUnion_cells : (⋃ j : Fin K, Dcell j) = D

/-- Unfolding equivalence for `IsUncertaintyPartition`. -/
theorem isUncertaintyPartition_iff {K : ℕ} {Y : Type*} [MeasurableSpace Y] (P : Measure Y)
    (Θ D : Set Y) (Dcell : Fin K → Set Y) :
    IsUncertaintyPartition P Θ D Dcell ↔
      Θ ⊆ D ∧ P Θᶜ = 0 ∧ (∀ j : Fin K, (Dcell j).Nonempty) ∧
        (∀ j : Fin K, MeasurableSet (Dcell j)) ∧
        (∀ i j : Fin K, i ≠ j → P (Dcell i ∩ Dcell j) = 0) ∧ (⋃ j : Fin K, Dcell j) = D :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

namespace IsUncertaintyPartition

variable {K : ℕ} {Y : Type*} [MeasurableSpace Y] {P : Measure Y} {Θ D : Set Y}
  {Dcell : Fin K → Set Y}

/-- Every cell `Dcell j` is contained in the over-approximating domain `D`. -/
theorem cell_subset (hpart : IsUncertaintyPartition P Θ D Dcell) (j : Fin K) : Dcell j ⊆ D :=
  hpart.iUnion_cells ▸ Set.subset_iUnion Dcell j

/-- The over-approximating domain `D` is measurable as a finite union of measurable cells. -/
theorem measurableSet_overapprox (hpart : IsUncertaintyPartition P Θ D Dcell) : MeasurableSet D :=
  hpart.iUnion_cells ▸ MeasurableSet.iUnion hpart.cell_measurable

/-- The complement of `D` has `P`-measure zero. -/
theorem measure_compl_overapprox (hpart : IsUncertaintyPartition P Θ D Dcell) : P Dᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr hpart.subset_overapprox) hpart.measure_compl_support

/-- The excess `D \ Θ` outside `Θ` has `P`-measure zero. -/
theorem measure_diff_support (hpart : IsUncertaintyPartition P Θ D Dcell) : P (D \ Θ) = 0 :=
  measure_mono_null (Set.sdiff_subset_compl D Θ) hpart.measure_compl_support

private lemma measure_eq_one_of_compl_null [IsProbabilityMeasure P] {S : Set Y} (hS : P Sᶜ = 0) :
    P S = 1 :=
  le_antisymm ((measure_mono (Set.subset_univ S)).trans_eq measure_univ) <| by
    calc (1 : ℝ≥0∞) = P (S ∪ Sᶜ) := by rw [Set.union_compl_self, measure_univ]
      _ ≤ P S + P Sᶜ := measure_union_le S Sᶜ
      _ = P S := by rw [hS, add_zero]

/-- Under a probability measure `P`, the support `Θ` has measure `1` (`P.real Θ = 1`). -/
theorem measure_support [IsProbabilityMeasure P] (hpart : IsUncertaintyPartition P Θ D Dcell) :
    P Θ = 1 := measure_eq_one_of_compl_null hpart.measure_compl_support

/-- Real-valued probability `P.real Θ = 1` under a probability measure `P`. -/
theorem measureReal_support [IsProbabilityMeasure P]
    (hpart : IsUncertaintyPartition P Θ D Dcell) : P.real Θ = 1 := by
  simp [Measure.real, hpart.measure_support]

/-- Under a probability measure `P`, the over-approximating domain `D` has measure `1`. -/
theorem measure_overapprox [IsProbabilityMeasure P]
    (hpart : IsUncertaintyPartition P Θ D Dcell) : P D = 1 :=
  measure_eq_one_of_compl_null hpart.measure_compl_overapprox

/-- Real-valued probability `P.real D = 1` under a probability measure `P`. -/
theorem measureReal_overapprox [IsProbabilityMeasure P]
    (hpart : IsUncertaintyPartition P Θ D Dcell) : P.real D = 1 := by
  simp [Measure.real, hpart.measure_overapprox]

/-- Under a probability measure `P`, any uncertainty partition has at least one cell (`0 < K`). -/
theorem pos_cells [IsProbabilityMeasure P] (hpart : IsUncertaintyPartition P Θ D Dcell) :
    0 < K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have hDempty : D = ∅ := by rw [← hpart.iUnion_cells]; simp
    have h1 : P D = 1 := hpart.measure_overapprox
    rw [hDempty, measure_empty] at h1; exact absurd h1 zero_ne_one
  · exact hK

private lemma measure_inter_union_of_ae_disjoint {U₁ U₂ : Set Y} (hU₁ : MeasurableSet U₁)
    (hdisj : P (U₁ ∩ U₂) = 0) (A : Set Y) :
    P (A ∩ (U₁ ∪ U₂)) = P (A ∩ U₁) + P (A ∩ U₂) := by
  have h1 := measure_inter_add_sdiff (μ := P) (A ∩ (U₁ ∪ U₂)) hU₁
  have hcap1 : A ∩ (U₁ ∪ U₂) ∩ U₁ = A ∩ U₁ := by
    ext θ; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
  have hdiff1 : (A ∩ (U₁ ∪ U₂)) \ U₁ = (A ∩ U₂) \ U₁ := by
    ext θ; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union]; tauto
  rw [hcap1, hdiff1] at h1
  have h2 := measure_inter_add_sdiff (μ := P) (A ∩ U₂) hU₁
  have hsub : A ∩ U₂ ∩ U₁ ⊆ U₁ ∩ U₂ := fun _ hθ ↦ ⟨hθ.2, hθ.1.2⟩
  rw [measure_mono_null hsub hdisj, zero_add] at h2
  exact h1.symm.trans (by rw [h2])

private lemma measure_inter_biUnion_eq_sum (hpart : IsUncertaintyPartition P Θ D Dcell) (A : Set Y)
    (s : Finset (Fin K)) : P (A ∩ ⋃ j ∈ s, Dcell j) = ∑ j ∈ s, P (A ∩ Dcell j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j₀ s hj₀ ih =>
    have hunion : (⋃ j ∈ insert j₀ s, Dcell j) = Dcell j₀ ∪ ⋃ j ∈ s, Dcell j := by simp
    have hdisj : P (Dcell j₀ ∩ ⋃ j ∈ s, Dcell j) = 0 := by
      rw [Set.inter_iUnion₂]
      exact nonpos_iff_eq_zero.mp <| (measure_biUnion_finset_le s _).trans_eq <|
        Finset.sum_eq_zero fun j hj ↦ hpart.ae_disjoint j₀ j (fun heq ↦ hj₀ (heq ▸ hj))
    rw [hunion, measure_inter_union_of_ae_disjoint (hpart.cell_measurable j₀) hdisj A, ih,
      Finset.sum_insert hj₀]

/-- Real-valued probability of a union of cells equals the sum of cell probabilities. -/
theorem measureReal_biUnion_eq_sum [IsFiniteMeasure P]
    (hpart : IsUncertaintyPartition P Θ D Dcell) (s : Finset (Fin K)) :
    P.real (⋃ j ∈ s, Dcell j) = ∑ j ∈ s, P.real (Dcell j) := by
  have h := hpart.measure_inter_biUnion_eq_sum Set.univ s
  rw [Set.univ_inter] at h; simp only [Measure.real, h, Set.univ_inter]
  exact ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _

/-- Law of total probability across the uncertainty partition:
`P.real A = ∑ j : Fin K, P.real (A ∩ Dcell j)` for every set `A : Set Y`. -/
theorem measureReal_eq_sum_inter [IsFiniteMeasure P]
    (hpart : IsUncertaintyPartition P Θ D Dcell) (A : Set Y) :
    P.real A = ∑ j : Fin K, P.real (A ∩ Dcell j) := by
  have h1 := measure_inter_add_sdiff (μ := P) A hpart.measurableSet_overapprox
  rw [measure_mono_null (Set.sdiff_subset_compl A D) hpart.measure_compl_overapprox, add_zero] at h1
  have huniv : (⋃ j ∈ (Finset.univ : Finset (Fin K)), Dcell j) = D := by
    simpa using hpart.iUnion_cells
  have hsum : P A = ∑ j : Fin K, P (A ∩ Dcell j) := by
    rw [← h1, ← huniv, hpart.measure_inter_biUnion_eq_sum A Finset.univ]
  simp only [Measure.real, hsum]; exact ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _

/-- The cell probabilities `P.real (Dcell j)` sum to `1` under any probability measure `P`. -/
theorem sum_measureReal_cells [IsProbabilityMeasure P]
    (hpart : IsUncertaintyPartition P Θ D Dcell) : ∑ j : Fin K, P.real (Dcell j) = 1 := by
  simpa using (hpart.measureReal_eq_sum_inter Set.univ).symm

end IsUncertaintyPartition

/-- Sample index set $\mathcal{C}^{(j)} = \{i \in \mathrm{Fin}\,N \mid \theta^{(i)} \in
\mathcal{D}^{(j)}\}$ of realizations falling into cell `j`. -/
def sampleCellIndices {N K : ℕ} {Y : Type*} (Dcell : Fin K → Set Y) (θs : Fin N → Y)
    (j : Fin K) : Finset (Fin N) := by
  classical exact Finset.univ.filter fun i ↦ θs i ∈ Dcell j

/-- Definitional equation for `sampleCellIndices` under decidable cell membership. -/
theorem sampleCellIndices_def {N K : ℕ} {Y : Type*} (Dcell : Fin K → Set Y) (θs : Fin N → Y)
    (j : Fin K) [DecidablePred (· ∈ Dcell j)] :
    sampleCellIndices Dcell θs j = Finset.univ.filter (fun i ↦ θs i ∈ Dcell j) := by
  classical rw [sampleCellIndices]; congr 1

/-- Membership characterization for `sampleCellIndices`. -/
@[simp, grind =]
theorem mem_sampleCellIndices_iff {N K : ℕ} {Y : Type*} (Dcell : Fin K → Set Y) (θs : Fin N → Y)
    (j : Fin K) (i : Fin N) : i ∈ sampleCellIndices Dcell θs j ↔ θs i ∈ Dcell j := by
  classical simp [sampleCellIndices]

/-- Empirical probability mass $\hat{p}^{(j)} = N^{-1} |\mathcal{C}^{(j)}|$ of cell `j`. -/
def empiricalCellProb {N K : ℕ} {Y : Type*} (Dcell : Fin K → Set Y) (θs : Fin N → Y)
    (j : Fin K) : ℝ :=
  (N : ℝ)⁻¹ * ((sampleCellIndices Dcell θs j).card : ℝ)

/-- Definitional equation for `empiricalCellProb`. -/
theorem empiricalCellProb_def {N K : ℕ} {Y : Type*} (Dcell : Fin K → Set Y) (θs : Fin N → Y)
    (j : Fin K) :
    empiricalCellProb Dcell θs j = (N : ℝ)⁻¹ * ((sampleCellIndices Dcell θs j).card : ℝ) := rfl

/-- Indicator-sum representation of `empiricalCellProb` via `Set.indicator`. -/
theorem empiricalCellProb_eq_sum_indicator {N K : ℕ} {Y : Type*} (Dcell : Fin K → Set Y)
    (θs : Fin N → Y) (j : Fin K) :
    empiricalCellProb Dcell θs j =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (Dcell j).indicator (1 : Y → ℝ) (θs i) := by
  classical
  rw [empiricalCellProb_def, sampleCellIndices_def, Finset.card_filter, Nat.cast_sum]
  exact congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ by
    by_cases h : θs i ∈ Dcell j <;> simp [h])

/-- Conditional-sum representation of `empiricalCellProb`. -/
theorem empiricalCellProb_eq_sum_ite {N K : ℕ} {Y : Type*} (Dcell : Fin K → Set Y)
    (θs : Fin N → Y) (j : Fin K) [DecidablePred (· ∈ Dcell j)] :
    empiricalCellProb Dcell θs j =
      (N : ℝ)⁻¹ * ∑ i : Fin N, if θs i ∈ Dcell j then (1 : ℝ) else 0 := by
  rw [empiricalCellProb_eq_sum_indicator]
  exact congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ by
    by_cases h : θs i ∈ Dcell j <;> simp [h])

/-- Every empirical cell probability is nonnegative. -/
theorem empiricalCellProb_nonneg {N K : ℕ} {Y : Type*} (Dcell : Fin K → Set Y) (θs : Fin N → Y)
    (j : Fin K) : 0 ≤ empiricalCellProb Dcell θs j := by rw [empiricalCellProb_def]; positivity

/-- Upper bound `empiricalCellProb Dcell θs j ≤ 1`. -/
theorem empiricalCellProb_le_one {N K : ℕ} {Y : Type*} (Dcell : Fin K → Set Y) (θs : Fin N → Y)
    (j : Fin K) : empiricalCellProb Dcell θs j ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [empiricalCellProb_def]
  · rw [empiricalCellProb_def, inv_mul_le_iff₀ (Nat.cast_pos.mpr hN), mul_one]
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)

namespace IsUncertaintyPartition

variable {N K : ℕ} {Y : Type*} [MeasurableSpace Y] {P : Measure Y} {Θ D : Set Y}
  {Dcell : Fin K → Set Y}

private def uniqueCellLocus (D : Set Y) (Dcell : Fin K → Set Y) : Set Y :=
  D ∩ (⋃ j₁ : Fin K, ⋃ j₂ : {j : Fin K // j ≠ j₁}, (Dcell j₁ ∩ Dcell j₂.val))ᶜ

private lemma measurableSet_uniqueCellLocus (hpart : IsUncertaintyPartition P Θ D Dcell) :
    MeasurableSet (uniqueCellLocus D Dcell) :=
  hpart.measurableSet_overapprox.inter
    (MeasurableSet.iUnion fun (j₁ : Fin K) ↦
      MeasurableSet.iUnion fun (j₂ : {j : Fin K // j ≠ j₁}) ↦
        (hpart.cell_measurable j₁).inter (hpart.cell_measurable j₂.val)).compl

private lemma measure_compl_uniqueCellLocus (hpart : IsUncertaintyPartition P Θ D Dcell) :
    P (uniqueCellLocus D Dcell)ᶜ = 0 := by
  rw [uniqueCellLocus, Set.compl_inter, compl_compl]
  exact measure_union_null hpart.measure_compl_overapprox <|
    measure_iUnion_null fun (j₁ : Fin K) ↦ measure_iUnion_null fun (j₂ : {j : Fin K // j ≠ j₁}) ↦
      hpart.ae_disjoint j₁ j₂.val j₂.property.symm

/-- Almost every `N`-sample under `Measure.pi (fun _ : Fin N ↦ P)` lies inside `D` and avoids all
pairwise cell overlaps. -/
theorem ae_unique_cell_mem [IsProbabilityMeasure P]
    (hpart : IsUncertaintyPartition P Θ D Dcell) :
    ∀ᵐ θs ∂Measure.pi (fun _ : Fin N ↦ P),
      (∀ i : Fin N, θs i ∈ D) ∧
        ∀ i : Fin N, ∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ¬ (θs i ∈ Dcell j₁ ∧ θs i ∈ Dcell j₂) := by
  let μN : Measure (Fin N → Y) := Measure.pi (fun _ : Fin N ↦ P)
  let U : Set Y := uniqueCellLocus D Dcell
  have hbad : μN (⋃ i : Fin N, {θs : Fin N → Y | θs i ∈ Uᶜ}) = 0 := by
    refine measure_iUnion_null fun i ↦ ?_
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ P) i
    change μN ((Function.eval i) ⁻¹' Uᶜ) = 0
    rw [hmp.measure_preimage hpart.measurableSet_uniqueCellLocus.compl.nullMeasurableSet]
    exact hpart.measure_compl_uniqueCellLocus
  rw [ae_iff]; refine measure_mono_null (fun θs hθs ↦ ?_) hbad
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_compl_iff]
  by_contra hnot; push Not at hnot; apply hθs
  refine ⟨fun i ↦ (hnot i).1, fun i j₁ j₂ hne hboth ↦ ?_⟩
  have hov := (hnot i).2
  simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_inter_iff] at hov; push Not at hov
  exact hov j₁ ⟨j₂, hne.symm⟩ hboth.1 hboth.2

/-- Almost surely under `Measure.pi`, `sampleCellIndices Dcell θs` is pairwise disjoint. -/
theorem ae_pairwiseDisjoint_sampleCellIndices [IsProbabilityMeasure P]
    (hpart : IsUncertaintyPartition P Θ D Dcell) :
    ∀ᵐ θs ∂Measure.pi (fun _ : Fin N ↦ P), Pairwise (Disjoint on sampleCellIndices Dcell θs) := by
  filter_upwards [hpart.ae_unique_cell_mem (N := N)] with θs hθs j₁ j₂ hne
  change Disjoint (sampleCellIndices Dcell θs j₁) (sampleCellIndices Dcell θs j₂)
  rw [Finset.disjoint_left]; intro i hi₁ hi₂
  exact hθs.2 i j₁ j₂ hne ⟨(mem_sampleCellIndices_iff Dcell θs j₁ i).mp hi₁,
    (mem_sampleCellIndices_iff Dcell θs j₂ i).mp hi₂⟩

/-- Almost surely under `Measure.pi`, the union of `sampleCellIndices Dcell θs` is `Finset.univ`. -/
theorem ae_biUnion_sampleCellIndices [IsProbabilityMeasure P]
    (hpart : IsUncertaintyPartition P Θ D Dcell) :
    ∀ᵐ θs ∂Measure.pi (fun _ : Fin N ↦ P),
      Finset.univ.biUnion (sampleCellIndices Dcell θs) = Finset.univ := by
  filter_upwards [hpart.ae_unique_cell_mem (N := N)] with θs hθs; ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, mem_sampleCellIndices_iff]
  exact Set.mem_iUnion.mp (hpart.iUnion_cells.symm ▸ hθs.1 i)

/-- Almost surely under `Measure.pi`, summing over `Fin N` decomposes across `sampleCellIndices`. -/
theorem ae_sum_sampleCellIndices [IsProbabilityMeasure P]
    (hpart : IsUncertaintyPartition P Θ D Dcell) :
    ∀ᵐ θs ∂Measure.pi (fun _ : Fin N ↦ P),
      ∀ {M : Type*} [AddCommMonoid M] (f : Fin N → M),
        ∑ i : Fin N, f i = ∑ j : Fin K, ∑ i ∈ sampleCellIndices Dcell θs j, f i := by
  filter_upwards [hpart.ae_pairwiseDisjoint_sampleCellIndices (N := N),
    hpart.ae_biUnion_sampleCellIndices (N := N)] with θs hdisj hbi
  intro M _ f
  have hpd : ((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint
      (sampleCellIndices Dcell θs) := fun _ _ _ _ hne ↦ hdisj hne
  rw [← Finset.sum_biUnion hpd, hbi]

/-- Almost surely under `Measure.pi` (`0 < N`), empirical cell probabilities sum to `1`. -/
theorem ae_sum_empiricalCellProb [IsProbabilityMeasure P]
    (hpart : IsUncertaintyPartition P Θ D Dcell) (hN : 0 < N) :
    ∀ᵐ θs ∂Measure.pi (fun _ : Fin N ↦ P), ∑ j : Fin K, empiricalCellProb Dcell θs j = 1 := by
  filter_upwards [hpart.ae_sum_sampleCellIndices (N := N)] with θs hsum
  simp_rw [empiricalCellProb_def, ← Finset.mul_sum]
  have hcard : (∑ j : Fin K, ((sampleCellIndices Dcell θs j).card : ℝ)) = (N : ℝ) := by
    simpa using (hsum (fun _ : Fin N ↦ (1 : ℝ))).symm
  rw [hcard, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')]

end IsUncertaintyPartition

section CentroidAndPP

variable {N K Z : ℕ} {X Y V : Type*}

/-- Sample cell centroid $|\mathcal{C}^{(j)}|^{-1} \sum_{i \in \mathcal{C}^{(j)}} \theta^{(i)}$ when
`sampleCellIndices Dcell θs j` is nonempty, and `defaultRep j` otherwise. -/
def sampleCellMean [AddCommGroup V] [Module ℝ V] (Dcell : Fin K → Set V) (θs : Fin N → V)
    (defaultRep : Fin K → V) (j : Fin K) : V :=
  if (sampleCellIndices Dcell θs j).Nonempty then
    ((sampleCellIndices Dcell θs j).card : ℝ)⁻¹ • ∑ i ∈ sampleCellIndices Dcell θs j, θs i
  else defaultRep j

/-- Definitional equation for `sampleCellMean`. -/
theorem sampleCellMean_def [AddCommGroup V] [Module ℝ V] (Dcell : Fin K → Set V) (θs : Fin N → V)
    (defaultRep : Fin K → V) (j : Fin K) :
    sampleCellMean Dcell θs defaultRep j =
      if (sampleCellIndices Dcell θs j).Nonempty then
        ((sampleCellIndices Dcell θs j).card : ℝ)⁻¹ • ∑ i ∈ sampleCellIndices Dcell θs j, θs i
      else defaultRep j := rfl

/-- When cell `j` contains at least one sample, `sampleCellMean` is the sample arithmetic mean. -/
theorem sampleCellMean_of_nonempty [AddCommGroup V] [Module ℝ V] (Dcell : Fin K → Set V)
    (θs : Fin N → V) (defaultRep : Fin K → V) {j : Fin K}
    (hne : (sampleCellIndices Dcell θs j).Nonempty) :
    sampleCellMean Dcell θs defaultRep j =
      ((sampleCellIndices Dcell θs j).card : ℝ)⁻¹ • ∑ i ∈ sampleCellIndices Dcell θs j, θs i :=
  ite_eq_left hne

/-- If `Dcell j` is convex and `sampleCellIndices Dcell θs j` is nonempty, `sampleCellMean` belongs
to `Dcell j`. -/
theorem sampleCellMean_mem_of_nonempty [AddCommGroup V] [Module ℝ V] {Dcell : Fin K → Set V}
    (θs : Fin N → V) (defaultRep : Fin K → V) {j : Fin K} (hconv : Convex ℝ (Dcell j))
    (hne : (sampleCellIndices Dcell θs j).Nonempty) :
    sampleCellMean Dcell θs defaultRep j ∈ Dcell j := by
  rw [sampleCellMean_of_nonempty Dcell θs defaultRep hne, Finset.smul_sum]
  refine hconv.sum_mem (fun _ _ ↦ by positivity) ?_
    (fun i hi ↦ (mem_sampleCellIndices_iff Dcell θs j i).mp hi)
  simp [Nat.cast_ne_zero.mpr hne.card_pos.ne']

/-- If `Dcell j` is convex and `defaultRep j ∈ Dcell j`, `sampleCellMean` always lies in
`Dcell j`. -/
theorem sampleCellMean_mem [AddCommGroup V] [Module ℝ V] {Dcell : Fin K → Set V} (θs : Fin N → V)
    {defaultRep : Fin K → V} {j : Fin K} (hconv : Convex ℝ (Dcell j))
    (hdef : defaultRep j ∈ Dcell j) : sampleCellMean Dcell θs defaultRep j ∈ Dcell j := by
  by_cases hne : (sampleCellIndices Dcell θs j).Nonempty
  · exact sampleCellMean_mem_of_nonempty θs defaultRep hconv hne
  · rw [sampleCellMean_def, ite_eq_right hne]; exact hdef

/-- Discrete partition-based objective $\sum_{j=1}^K \hat{p}^{(j)} J(x, \hat{\theta}^{(j)})$. -/
def partitionObj (hp : Fin K → ℝ) (htheta : Fin K → Y) (J : X → Y → ℝ) (x : X) : ℝ :=
  ∑ j : Fin K, hp j * J x (htheta j)

/-- Definitional equation for `partitionObj`. -/
theorem partitionObj_def (hp : Fin K → ℝ) (htheta : Fin K → Y) (J : X → Y → ℝ) (x : X) :
    partitionObj hp htheta J x = ∑ j : Fin K, hp j * J x (htheta j) := rfl

/-- Nonnegativity of `partitionObj` for nonnegative weights `hp` and cost evaluations. -/
theorem partitionObj_nonneg {hp : Fin K → ℝ} {htheta : Fin K → Y} {J : X → Y → ℝ} {x : X}
    (hhp : ∀ j, 0 ≤ hp j) (hJ : ∀ j, 0 ≤ J x (htheta j)) : 0 ≤ partitionObj hp htheta J x :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hhp j) (hJ j)

/-- Robust cell-satisfaction predicate $\bigvee_{h=1}^Z (\forall \theta \in \mathcal{D}^{(j)},\,
g_h(x, \theta) \le 0)$. -/
def IsCellRobustSatisfied (Dcell : Fin K → Set Y) (g : Fin Z → X → Y → ℝ) (x : X)
    (j : Fin K) : Prop :=
  ∃ h : Fin Z, ∀ θ ∈ Dcell j, g h x θ ≤ 0

/-- Definitional equivalence for `IsCellRobustSatisfied`. -/
theorem isCellRobustSatisfied_def (Dcell : Fin K → Set Y) (g : Fin Z → X → Y → ℝ) (x : X)
    (j : Fin K) : IsCellRobustSatisfied Dcell g x j ↔ ∃ h : Fin Z, ∀ θ ∈ Dcell j, g h x θ ≤ 0 :=
  Iff.rfl

/-- Elementwise robustification equivalence for multidimensional constraints
`g h = maxConstraint (gm h)`. -/
theorem isCellRobustSatisfied_maxConstraint_iff {L : Fin Z → ℕ} [∀ h, NeZero (L h)]
    (Dcell : Fin K → Set Y) (gm : ∀ h : Fin Z, Fin (L h) → X → Y → ℝ) (x : X) (j : Fin K) :
    IsCellRobustSatisfied Dcell (fun h ↦ maxConstraint (gm h)) x j ↔
      ∃ h : Fin Z, ∀ θ ∈ Dcell j, ∀ l : Fin (L h), gm h l x θ ≤ 0 := by simp [IsCellRobustSatisfied]

/-- Feasible set $\mathcal{F}_{\mathrm{PP}_\varepsilon}$ of the partition-based problem
$\mathrm{PP}_\varepsilon$. -/
def partitionFeasibleSet (𝒳 : Set X) (Dcell : Fin K → Set Y) (hp : Fin K → ℝ)
    (g : Fin Z → X → Y → ℝ) (ε : ℝ) : Set X :=
  {x ∈ 𝒳 | 1 - ε ≤ ∑ j : Fin K, {j | IsCellRobustSatisfied Dcell g x j}.indicator hp j}

/-- Definitional equation for `partitionFeasibleSet`. -/
theorem partitionFeasibleSet_def (𝒳 : Set X) (Dcell : Fin K → Set Y) (hp : Fin K → ℝ)
    (g : Fin Z → X → Y → ℝ) (ε : ℝ) :
    partitionFeasibleSet 𝒳 Dcell hp g ε =
      {x ∈ 𝒳 | 1 - ε ≤ ∑ j : Fin K, {j | IsCellRobustSatisfied Dcell g x j}.indicator hp j} := rfl

/-- Conditional-sum membership characterization for `partitionFeasibleSet`. -/
@[simp, grind =]
theorem mem_partitionFeasibleSet_iff (𝒳 : Set X) (Dcell : Fin K → Set Y) (hp : Fin K → ℝ)
    (g : Fin Z → X → Y → ℝ) (ε : ℝ) (x : X)
    [DecidablePred (IsCellRobustSatisfied Dcell g x)] :
    x ∈ partitionFeasibleSet 𝒳 Dcell hp g ε ↔
      x ∈ 𝒳 ∧ 1 - ε ≤ ∑ j : Fin K, if IsCellRobustSatisfied Dcell g x j then hp j else 0 := by
  simp only [partitionFeasibleSet_def, Set.mem_sep_iff]
  have heq : (∑ j : Fin K, {j | IsCellRobustSatisfied Dcell g x j}.indicator hp j) =
      ∑ j : Fin K, if IsCellRobustSatisfied Dcell g x j then hp j else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases h : IsCellRobustSatisfied Dcell g x j <;> simp [h]
  rw [heq]

/-- Every partition-feasible point belongs to `𝒳`. -/
theorem partitionFeasibleSet_subset (𝒳 : Set X) (Dcell : Fin K → Set Y) (hp : Fin K → ℝ)
    (g : Fin Z → X → Y → ℝ) (ε : ℝ) : partitionFeasibleSet 𝒳 Dcell hp g ε ⊆ 𝒳 := fun _ hx ↦ hx.1

/-- Monotonicity of `partitionFeasibleSet` in the risk parameter `ε`. -/
theorem partitionFeasibleSet_mono (𝒳 : Set X) (Dcell : Fin K → Set Y) (hp : Fin K → ℝ)
    (g : Fin Z → X → Y → ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    partitionFeasibleSet 𝒳 Dcell hp g ε₁ ⊆ partitionFeasibleSet 𝒳 Dcell hp g ε₂ :=
  fun _ ⟨hx, hs⟩ ↦ ⟨hx, by linarith⟩

/-- Optimal value $J^\star_{\mathrm{PP}_\varepsilon}$ of $\mathrm{PP}_\varepsilon$. -/
def partitionOptVal (𝒳 : Set X) (Dcell : Fin K → Set Y) (hp : Fin K → ℝ) (htheta : Fin K → Y)
    (J : X → Y → ℝ) (g : Fin Z → X → Y → ℝ) (ε : ℝ) : ℝ :=
  sInf (partitionObj hp htheta J '' partitionFeasibleSet 𝒳 Dcell hp g ε)

/-- Definitional equation for `partitionOptVal`. -/
theorem partitionOptVal_def (𝒳 : Set X) (Dcell : Fin K → Set Y) (hp : Fin K → ℝ)
    (htheta : Fin K → Y) (J : X → Y → ℝ) (g : Fin Z → X → Y → ℝ) (ε : ℝ) :
    partitionOptVal 𝒳 Dcell hp htheta J g ε =
      sInf (partitionObj hp htheta J '' partitionFeasibleSet 𝒳 Dcell hp g ε) := rfl

/-- Nonnegativity of `partitionOptVal` for nonnegative weights `hp` and nonnegative `J` on `𝒳`. -/
theorem partitionOptVal_nonneg (𝒳 : Set X) (Dcell : Fin K → Set Y) {hp : Fin K → ℝ}
    (htheta : Fin K → Y) {J : X → Y → ℝ} (g : Fin Z → X → Y → ℝ) (ε : ℝ)
    (hhp : ∀ j, 0 ≤ hp j) (hJ : ∀ x ∈ 𝒳, ∀ j, 0 ≤ J x (htheta j)) :
    0 ≤ partitionOptVal 𝒳 Dcell hp htheta J g ε := by
  rw [partitionOptVal_def]; refine Real.sInf_nonneg ?_
  rintro _ ⟨x, hx, rfl⟩; exact partitionObj_nonneg hhp (hJ x hx.1)

/-- Increasing the risk parameter `ε` decreases or preserves `partitionOptVal`. -/
theorem partitionOptVal_anti (𝒳 : Set X) (Dcell : Fin K → Set Y) (hp : Fin K → ℝ)
    (htheta : Fin K → Y) (J : X → Y → ℝ) (g : Fin Z → X → Y → ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (hne : (partitionFeasibleSet 𝒳 Dcell hp g ε₁).Nonempty)
    (hbdd : BddBelow (partitionObj hp htheta J '' partitionFeasibleSet 𝒳 Dcell hp g ε₂)) :
    partitionOptVal 𝒳 Dcell hp htheta J g ε₂ ≤ partitionOptVal 𝒳 Dcell hp htheta J g ε₁ :=
  csInf_le_csInf hbdd (hne.image _) (Set.image_mono (partitionFeasibleSet_mono 𝒳 Dcell hp g hε))

end CentroidAndPP

end UncertaintyPartition

/-! ### 3. Sample complexity & uniform subset concentration (Section III.B & Appendix A) -/

section SampleConcentration

/-- Sample-complexity condition $N \ge \frac{K \log 2 + \log(1 / \beta)}{2 \delta^2}$, guarded by
the standing positivity and range conditions `0 < N`, `0 < K`, `0 < δ`, and `0 < β ≤ 1`
(`\label{ass:uniform:M}`, with `0 < K` and `0 < N` from Section III.A; the risk-budget
condition `δ ≤ ε` is enforced at problem-level theorem call sites where `ε` is in scope). -/
def HasSampleComplexity (N K : ℕ) (δ β : ℝ) : Prop :=
  0 < N ∧ 0 < K ∧ 0 < δ ∧ 0 < β ∧ β ≤ 1 ∧
    ((K : ℝ) * Real.log 2 + Real.log (1 / β)) / (2 * δ ^ 2) ≤ (N : ℝ)

/-- Definitional equivalence for `HasSampleComplexity`. -/
theorem hasSampleComplexity_def (N K : ℕ) (δ β : ℝ) :
    HasSampleComplexity N K δ β ↔
      0 < N ∧ 0 < K ∧ 0 < δ ∧ 0 < β ∧ β ≤ 1 ∧
        ((K : ℝ) * Real.log 2 + Real.log (1 / β)) / (2 * δ ^ 2) ≤ (N : ℝ) := Iff.rfl

/-- Construct `HasSampleComplexity N K δ β` from `0 < K`, `0 < δ`, `0 < β ≤ 1`, and the
sample-complexity inequality (which automatically forces `0 < N`). -/
theorem HasSampleComplexity.of_bound {N K : ℕ} {δ β : ℝ} (hK : 0 < K) (hδ0 : 0 < δ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hbound : ((K : ℝ) * Real.log 2 + Real.log (1 / β)) / (2 * δ ^ 2) ≤ (N : ℝ)) :
    HasSampleComplexity N K δ β := by
  have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogβ : 0 ≤ Real.log (1 / β) := Real.log_nonneg (one_le_one_div hβ0 hβ1)
  have hnum_pos : 0 < (K : ℝ) * Real.log 2 + Real.log (1 / β) := by nlinarith
  have hN : 0 < N := Nat.cast_pos.mp (lt_of_lt_of_le (div_pos hnum_pos (by positivity)) hbound)
  exact ⟨hN, hK, hδ0, hβ0, hβ1, hbound⟩

/-- Extract the sample-complexity inequality from `HasSampleComplexity N K δ β`. -/
theorem HasSampleComplexity.bound {N K : ℕ} {δ β : ℝ}
    (hsample : HasSampleComplexity N K δ β) :
    ((K : ℝ) * Real.log 2 + Real.log (1 / β)) / (2 * δ ^ 2) ≤ (N : ℝ) :=
  hsample.2.2.2.2.2

/-- For `0 < K`, `0 < δ`, and `0 < β ≤ 1`, `HasSampleComplexity N K δ β` forces `0 < N`. -/
theorem HasSampleComplexity.pos_samples {N K : ℕ} {δ β : ℝ} (hK : 0 < K) (hδ0 : 0 < δ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hsample : HasSampleComplexity N K δ β) : 0 < N :=
  (HasSampleComplexity.of_bound hK hδ0 hβ0 hβ1 hsample.bound).1

/-- Worst-case empirical-to-true probability discrepancy across all subsets of cells. -/
def maxSubsetProbError {N K : ℕ} {Y : Type*} [MeasurableSpace Y] (P : Measure Y)
    (Dcell : Fin K → Set Y) (θs : Fin N → Y) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun J : Finset (Fin K) ↦
    |∑ j ∈ J, (P.real (Dcell j) - empiricalCellProb Dcell θs j)|

/-- Definitional equation for `maxSubsetProbError`. -/
theorem maxSubsetProbError_def {N K : ℕ} {Y : Type*} [MeasurableSpace Y] (P : Measure Y)
    (Dcell : Fin K → Set Y) (θs : Fin N → Y) :
    maxSubsetProbError P Dcell θs =
      Finset.univ.sup' Finset.univ_nonempty fun J : Finset (Fin K) ↦
        |∑ j ∈ J, (P.real (Dcell j) - empiricalCellProb Dcell θs j)| := rfl

/-- Threshold characterization of `maxSubsetProbError`. -/
@[simp, grind =]
theorem maxSubsetProbError_le_iff {N K : ℕ} {Y : Type*} [MeasurableSpace Y] (P : Measure Y)
    (Dcell : Fin K → Set Y) (θs : Fin N → Y) (δ : ℝ) :
    maxSubsetProbError P Dcell θs ≤ δ ↔
      ∀ J : Finset (Fin K), |∑ j ∈ J, (P.real (Dcell j) - empiricalCellProb Dcell θs j)| ≤ δ := by
  simp [maxSubsetProbError_def, Finset.sup'_le_iff]

private def cellAssign {K : ℕ} (hK : 0 < K) {Y : Type*} (Dcell : Fin K → Set Y) (θ : Y) :
    Fin K := by
  classical
  exact if h : (Finset.univ.filter (fun j : Fin K ↦ θ ∈ Dcell j)).Nonempty then
    (Finset.univ.filter (fun j : Fin K ↦ θ ∈ Dcell j)).min' h
  else ⟨0, hK⟩

private lemma cellAssign_eq_iff_of_unique {K : ℕ} (hK : 0 < K) {Y : Type*}
    {D : Set Y} {Dcell : Fin K → Set Y} (hiUnion : (⋃ j : Fin K, Dcell j) = D) {θ : Y}
    (hD : θ ∈ D) (huniq : ∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ¬ (θ ∈ Dcell j₁ ∧ θ ∈ Dcell j₂))
    (j : Fin K) : cellAssign hK Dcell θ = j ↔ θ ∈ Dcell j := by
  classical
  obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp (hiUnion.symm ▸ hD)
  have hne : (Finset.univ.filter (fun k : Fin K ↦ θ ∈ Dcell k)).Nonempty :=
    ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩⟩
  have hmem_min : θ ∈ Dcell (cellAssign hK Dcell θ) := by
    rw [cellAssign, dite_eq_left hne]; exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  refine ⟨fun heq ↦ heq ▸ hmem_min, fun hj ↦ ?_⟩
  by_contra hne_j; exact huniq (cellAssign hK Dcell θ) j hne_j ⟨hmem_min, hj⟩

private lemma measurable_cellAssign {K : ℕ} (hK : 0 < K) {Y : Type*} [MeasurableSpace Y]
    {Dcell : Fin K → Set Y} (hmeas : ∀ j : Fin K, MeasurableSet (Dcell j)) :
    Measurable (cellAssign hK Dcell) := by
  classical
  intro t _
  have hpre : cellAssign hK Dcell ⁻¹' t =
      ⋃ j ∈ t.toFinite.toFinset, {θ : Y | cellAssign hK Dcell θ = j} := by ext θ; simp
  rw [hpre]; refine Finset.measurableSet_biUnion _ fun j _ ↦ ?_
  have hset : {θ : Y | cellAssign hK Dcell θ = j} =
      (Dcell j ∩ ⋂ k : {k : Fin K // k < j}, (Dcell k.val)ᶜ) ∪
        (if j = ⟨0, hK⟩ then (⋃ k : Fin K, Dcell k)ᶜ else ∅) := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff]
    by_cases hne : (Finset.univ.filter (fun k : Fin K ↦ θ ∈ Dcell k)).Nonempty
    · rw [cellAssign, dite_eq_left hne]
      have hnot_compl : ¬ θ ∈ (if j = ⟨0, hK⟩ then (⋃ k : Fin K, Dcell k)ᶜ else ∅) := by
        obtain ⟨k, hk⟩ := hne
        split_ifs
        · exact fun hc ↦ hc (Set.mem_iUnion.mpr ⟨k, (Finset.mem_filter.mp hk).2⟩)
        · exact Set.notMem_empty θ
      simp only [hnot_compl, or_false]
      refine ⟨fun hmin ↦ ⟨?_, fun ⟨k, hkj⟩ hk_in ↦ ?_⟩, fun ⟨hj_in, hless⟩ ↦ ?_⟩
      · have hm := Finset.min'_mem (Finset.univ.filter (fun k : Fin K ↦ θ ∈ Dcell k)) hne
        rw [hmin] at hm; exact (Finset.mem_filter.mp hm).2
      · have hle := Finset.min'_le (Finset.univ.filter (fun k : Fin K ↦ θ ∈ Dcell k)) k
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_in⟩)
        rw [hmin] at hle; exact not_lt_of_ge hle hkj
      · refine le_antisymm
          (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_in⟩)) ?_
        by_contra hnotle
        have hm := Finset.min'_mem (Finset.univ.filter (fun k : Fin K ↦ θ ∈ Dcell k)) hne
        exact hless ⟨_, lt_of_not_ge hnotle⟩ (Finset.mem_filter.mp hm).2
    · rw [cellAssign, dite_eq_right hne]
      have hnone : ∀ k : Fin K, θ ∉ Dcell k := fun k hk ↦
        hne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      by_cases hj0 : j = ⟨0, hK⟩
      · subst hj0; simp [hnone]
      · simp [hj0, Ne.symm hj0, hnone j]
  rw [hset]
  refine ((hmeas j).inter
    (MeasurableSet.iInter fun (k : {k : Fin K // k < j}) ↦ (hmeas k.val).compl)).union ?_
  split_ifs <;> [exact (MeasurableSet.iUnion hmeas).compl; exact MeasurableSet.empty]

/-- **Uniform subset probability concentration**: under an uncertainty partition `Dcell` and sample
complexity `HasSampleComplexity N K δ β` (`0 < δ`, `0 < β ≤ 1`), `maxSubsetProbError P Dcell θs ≤ δ`
holds with product probability at least `1 - β`. -/
theorem uniform_subset_prob_concentration {N K : ℕ} {Y : Type*} [MeasurableSpace Y]
    (P : Measure Y) [IsProbabilityMeasure P] {Θ D : Set Y} {Dcell : Fin K → Set Y}
    (hpart : IsUncertaintyPartition P Θ D Dcell) {δ β : ℝ} (hδ0 : 0 < δ) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hsample : HasSampleComplexity N K δ β) :
    1 - β ≤ (Measure.pi (fun _ : Fin N ↦ P)).real {θs | maxSubsetProbError P Dcell θs ≤ δ} := by
  classical
  have hK : 0 < K := hpart.pos_cells
  have hN : 0 < N := hsample.pos_samples hK hδ0 hβ0 hβ1
  let μN : Measure (Fin N → Y) := Measure.pi (fun _ : Fin N ↦ P)
  let cMap : Y → Fin K := cellAssign hK Dcell
  have hc_meas : Measurable cMap := measurable_cellAssign hK hpart.cell_measurable
  let X : Fin N → (Fin N → Y) → Fin K := fun i θs ↦ cMap (θs i)
  let p₀ : Fin K → ℝ := fun j ↦ P.real (Dcell j)
  have hX_ae : ∀ i : Fin N, AEMeasurable (X i) μN :=
    fun i ↦ (hc_meas.comp (measurable_pi_apply i)).aemeasurable
  have hX_indep : ProbabilityTheory.iIndepFun X μN :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ hc_meas.aemeasurable)
  have hlaw : ∀ (i : Fin N) (j : Fin K), μN.real {θs | X i θs = j} = p₀ j := by
    intro i j
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ P) i
    have hmeas_eq : μN {θs | X i θs = j} = P {θ | cMap θ = j} :=
      hmp.measure_preimage (hc_meas (measurableSet_singleton j)).nullMeasurableSet
    have hae_iff : ∀ᵐ θ ∂P, θ ∈ {θ : Y | cMap θ = j} ↔ θ ∈ Dcell j := by
      rw [ae_iff]
      refine measure_mono_null (fun θ hθ ↦ ?_) hpart.measure_compl_uniqueCellLocus
      rw [Set.mem_compl_iff]; intro hU
      have huniq : ∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ¬ (θ ∈ Dcell j₁ ∧ θ ∈ Dcell j₂) := by
        intro j₁ j₂ hne hboth
        have hov := hU.2
        simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_inter_iff] at hov; push Not at hov
        exact hov j₁ ⟨j₂, hne.symm⟩ hboth.1 hboth.2
      exact hθ (cellAssign_eq_iff_of_unique hK hpart.iUnion_cells hU.1 huniq j)
    simp only [Measure.real, hmeas_eq, measure_congr hae_iff, p₀]
  have htail := ProbabilityTheory.weissman_l1_tail_le hN hX_ae hX_indep hlaw
    (ε := 2 * δ) (by positivity)
  have hexp_le :
      Real.exp (-(N : ℝ) * (2 * δ) ^ 2 / 2 + (Fintype.card (Fin K) : ℝ) * Real.log 2) ≤ β := by
    rw [Fintype.card_fin]
    have hmul := (div_le_iff₀ (by positivity : 0 < 2 * δ ^ 2)).mp hsample.bound
    rw [one_div, Real.log_inv] at hmul
    exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hβ0)
  let U_N : Set (Fin N → Y) :=
    {θs | (∀ i : Fin N, θs i ∈ D) ∧
      ∀ i : Fin N, ∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ¬ (θs i ∈ Dcell j₁ ∧ θs i ∈ Dcell j₂)}
  have hUN_null : μN U_Nᶜ = 0 := ae_iff.mp hpart.ae_unique_cell_mem
  have hp₀_wv : MeasureTheory.IsWeightVec p₀ :=
    ⟨fun _ ↦ measureReal_nonneg, hpart.sum_measureReal_cells⟩
  let G : Set (Fin N → Y) := {θs | maxSubsetProbError P Dcell θs ≤ δ}
  have hcompl_sub :
      Gᶜ ⊆ {θs | 2 * δ ≤ ProbabilityTheory.empiricalL1Dist X p₀ θs} ∪ U_Nᶜ := by
    intro θs hθs
    by_cases hUN : θs ∈ U_N
    · left
      have hfreq : ProbabilityTheory.empiricalFreq X θs = empiricalCellProb Dcell θs := by
        ext j; rw [ProbabilityTheory.empiricalFreq_def, empiricalCellProb_eq_sum_ite]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hiff := cellAssign_eq_iff_of_unique hK hpart.iUnion_cells (hUN.1 i) (hUN.2 i) j
        by_cases hmem : θs i ∈ Dcell j
        · rw [ite_eq_left (hiff.mpr hmem), ite_eq_left hmem]
        · rw [ite_eq_right (fun heq ↦ hmem (hiff.mp heq)), ite_eq_right hmem]
      have hemp_wv : MeasureTheory.IsWeightVec (ProbabilityTheory.empiricalFreq X θs) :=
        ProbabilityTheory.isWeightVec_empiricalFreq hN X θs
      simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, maxSubsetProbError_le_iff] at hθs
      push Not at hθs; obtain ⟨J, hJ⟩ := hθs; rw [← hfreq] at hJ
      simp only [Set.mem_ofPred_eq, ProbabilityTheory.empiricalL1Dist_def]
      rcases lt_abs.mp hJ with hpos | hneg
      · have hbound := ProbabilityTheory.two_mul_sum_sub_le_l1Dist hemp_wv hp₀_wv J
        have hsymm : (∑ s : Fin K, |p₀ s - ProbabilityTheory.empiricalFreq X θs s|) =
            ∑ s : Fin K, |ProbabilityTheory.empiricalFreq X θs s - p₀ s| :=
          Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _
        linarith
      · have hbound := ProbabilityTheory.two_mul_sum_sub_le_l1Dist hp₀_wv hemp_wv J
        have hneg_sum : -(∑ j ∈ J, (p₀ j - ProbabilityTheory.empiricalFreq X θs j)) =
            ∑ j ∈ J, (ProbabilityTheory.empiricalFreq X θs j - p₀ j) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith
    · exact Or.inr hUN
  have hGc_le : μN.real Gᶜ ≤ β := by
    calc μN.real Gᶜ ≤ μN.real {θs | 2 * δ ≤ ProbabilityTheory.empiricalL1Dist X p₀ θs} +
          μN.real U_Nᶜ := (measureReal_mono hcompl_sub).trans (measureReal_union_le _ _)
      _ = μN.real {θs | 2 * δ ≤ ProbabilityTheory.empiricalL1Dist X p₀ θs} := by
          simp [Measure.real, hUN_null]
      _ ≤ β := htail.trans hexp_le
  have huniv : (1 : ℝ) ≤ μN.real G + μN.real Gᶜ := by
    rw [← probReal_univ (μ := μN), ← Set.union_compl_self G]; exact measureReal_union_le G Gᶜ
  linarith

end SampleConcentration

/-! ### 4. Probabilistic feasibility & relaxed outer inclusion (Sections IV.A, IV.B & Appendix B) -/

section FeasibilityAndRelaxation

/-- Deterministic feasibility bridge: `maxSubsetProbError P Dcell θs ≤ δ` implies
`partitionFeasibleSet 𝒳 Dcell (empiricalCellProb Dcell θs) g (ε - δ) ⊆
chanceFeasibleSet P 𝒳 (minConstraint g) ε`. -/
theorem partitionFeasibleSet_subset_chanceFeasibleSet_of_maxSubsetProbError_le
    {N K Z : ℕ} [NeZero Z] {X Y : Type*} [MeasurableSpace Y] (P : Measure Y)
    [IsProbabilityMeasure P] (𝒳 : Set X) {Θ D : Set Y} {Dcell : Fin K → Set Y}
    (hpart : IsUncertaintyPartition P Θ D Dcell) (g : Fin Z → X → Y → ℝ) (ε δ : ℝ)
    {θs : Fin N → Y} (herr : maxSubsetProbError P Dcell θs ≤ δ) :
    partitionFeasibleSet 𝒳 Dcell (empiricalCellProb Dcell θs) g (ε - δ) ⊆
      chanceFeasibleSet P 𝒳 (minConstraint g) ε := by
  classical
  intro x hx_mem
  obtain ⟨hx, hfeas⟩ := (mem_partitionFeasibleSet_iff 𝒳 Dcell (empiricalCellProb Dcell θs) g
    (ε - δ) x).mp hx_mem
  refine ⟨hx, ?_⟩
  let Jx : Finset (Fin K) := Finset.univ.filter fun j ↦ IsCellRobustSatisfied Dcell g x j
  have hsum_emp : (∑ j : Fin K,
      if IsCellRobustSatisfied Dcell g x j then empiricalCellProb Dcell θs j else 0) =
      ∑ j ∈ Jx, empiricalCellProb Dcell θs j :=
    (Finset.sum_filter (fun j ↦ IsCellRobustSatisfied Dcell g x j) _).symm
  rw [hsum_emp] at hfeas
  have herr_Jx := (maxSubsetProbError_le_iff P Dcell θs δ).mp herr Jx
  have hdiff : ∑ j ∈ Jx, empiricalCellProb Dcell θs j - ∑ j ∈ Jx, P.real (Dcell j) ≤ δ := by
    have hneg := neg_le_of_abs_le herr_Jx; rw [Finset.sum_sub_distrib] at hneg; linarith
  let Ex : Set Y := {θ | minConstraint g x θ ≤ 0}
  have hsum_true : ∑ j ∈ Jx, P.real (Dcell j) =
      ∑ j : Fin K, if IsCellRobustSatisfied Dcell g x j then P.real (Dcell j) else 0 :=
    Finset.sum_filter (fun j ↦ IsCellRobustSatisfied Dcell g x j) (fun j ↦ P.real (Dcell j))
  have hcell_le : ∑ j ∈ Jx, P.real (Dcell j) ≤ P.real Ex := by
    rw [hpart.measureReal_eq_sum_inter Ex, hsum_true]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hrob : IsCellRobustSatisfied Dcell g x j
    · rw [ite_eq_left hrob]; obtain ⟨h, hh⟩ := hrob
      exact measureReal_mono fun θ hθ ↦ ⟨(minConstraint_le g h x θ).trans (hh θ hθ), hθ⟩
    · rw [ite_eq_right hrob]; exact measureReal_nonneg
  linarith

/-- **Probabilistic feasibility of the tightened partition-based problem**: under an uncertainty
partition and `HasSampleComplexity N K δ β`, every solution of $\mathrm{PP}_{\varepsilon - \delta}$
is feasible for $\mathrm{CP}_\varepsilon$ with product probability at least `1 - β`. -/
theorem probabilistic_feasibility {N K Z : ℕ} [NeZero Z] {X Y : Type*} [MeasurableSpace Y]
    (P : Measure Y) [IsProbabilityMeasure P] (𝒳 : Set X) {Θ D : Set Y}
    {Dcell : Fin K → Set Y} (hpart : IsUncertaintyPartition P Θ D Dcell)
    (g : Fin Z → X → Y → ℝ) (ε : ℝ) {δ β : ℝ} (hδ0 : 0 < δ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsample : HasSampleComplexity N K δ β) :
    1 - β ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
      {θs | partitionFeasibleSet 𝒳 Dcell (empiricalCellProb Dcell θs) g (ε - δ) ⊆
        chanceFeasibleSet P 𝒳 (minConstraint g) ε} :=
  (uniform_subset_prob_concentration P hpart hδ0 hβ0 hβ1 hsample).trans <|
    measureReal_mono fun _ herr ↦
      partitionFeasibleSet_subset_chanceFeasibleSet_of_maxSubsetProbError_le
        P 𝒳 hpart g ε δ herr

section RelaxedDefs

variable {K Z : ℕ} {X Y : Type*}

/-- Relaxation growth-bound condition $g_h(x, \hat{\theta}^{(j)}) - g_h(x, \theta) \le
\gamma^{(j)}_h(x, \hat{\theta}^{(j)})$ on `𝒳` and `Dcell j`, with nonnegativity on `𝒳`. -/
structure IsRelaxationBound (𝒳 : Set X) (Dcell : Fin K → Set Y) (g : Fin Z → X → Y → ℝ)
    (htheta : Fin K → Y) (γ : Fin K → Fin Z → X → Y → ℝ) : Prop where
  nonneg : ∀ j : Fin K, ∀ h : Fin Z, ∀ x ∈ 𝒳, 0 ≤ γ j h x (htheta j)
  sub_le : ∀ j : Fin K, ∀ h : Fin Z, ∀ x ∈ 𝒳, ∀ θ ∈ Dcell j,
    g h x (htheta j) - g h x θ ≤ γ j h x (htheta j)

/-- Unfolding equivalence for `IsRelaxationBound`. -/
theorem isRelaxationBound_iff (𝒳 : Set X) (Dcell : Fin K → Set Y) (g : Fin Z → X → Y → ℝ)
    (htheta : Fin K → Y) (γ : Fin K → Fin Z → X → Y → ℝ) :
    IsRelaxationBound 𝒳 Dcell g htheta γ ↔
      (∀ j : Fin K, ∀ h : Fin Z, ∀ x ∈ 𝒳, 0 ≤ γ j h x (htheta j)) ∧
        ∀ j : Fin K, ∀ h : Fin Z, ∀ x ∈ 𝒳, ∀ θ ∈ Dcell j,
          g h x (htheta j) - g h x θ ≤ γ j h x (htheta j) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Nonnegativity of `γ` follows automatically when every `htheta j` lies in `Dcell j`. -/
theorem IsRelaxationBound.of_mem_cell {𝒳 : Set X} {Dcell : Fin K → Set Y} {g : Fin Z → X → Y → ℝ}
    {htheta : Fin K → Y} {γ : Fin K → Fin Z → X → Y → ℝ} (hmem : ∀ j : Fin K, htheta j ∈ Dcell j)
    (hsub : ∀ j : Fin K, ∀ h : Fin Z, ∀ x ∈ 𝒳, ∀ θ ∈ Dcell j,
      g h x (htheta j) - g h x θ ≤ γ j h x (htheta j)) :
    IsRelaxationBound 𝒳 Dcell g htheta γ :=
  ⟨fun j h x hx ↦ by simpa using hsub j h x hx (htheta j) (hmem j), hsub⟩

/-- Lipschitz-based relaxation bound $\gamma^{(j)}_h(x, \hat{\theta}) =
L_h(x) \sup_{\theta \in \mathcal{D}^{(j)}} \mathrm{dist}(\hat{\theta}, \theta)$. -/
def lipschitzRelaxationBound [PseudoMetricSpace Y] (Dcell : Fin K → Set Y) (L : Fin Z → X → ℝ)
    (j : Fin K) (h : Fin Z) (x : X) (θ_rep : Y) : ℝ :=
  L h x * sSup ((fun θ ↦ dist θ_rep θ) '' Dcell j)

/-- Definitional equation for `lipschitzRelaxationBound`. -/
theorem lipschitzRelaxationBound_def [PseudoMetricSpace Y] (Dcell : Fin K → Set Y)
    (L : Fin Z → X → ℝ) (j : Fin K) (h : Fin Z) (x : X) (θ_rep : Y) :
    lipschitzRelaxationBound Dcell L j h x θ_rep =
      L h x * sSup ((fun θ ↦ dist θ_rep θ) '' Dcell j) := rfl

/-- Sufficiency of second-argument Lipschitz growth on bounded nonempty cells for
`IsRelaxationBound`. -/
theorem isRelaxationBound_lipschitzRelaxationBound [PseudoMetricSpace Y] {𝒳 : Set X}
    {Dcell : Fin K → Set Y} {g : Fin Z → X → Y → ℝ} {htheta : Fin K → Y} {L : Fin Z → X → ℝ}
    (hne : ∀ j : Fin K, (Dcell j).Nonempty) (hbdd : ∀ j : Fin K, Bornology.IsBounded (Dcell j))
    (hL_nonneg : ∀ h : Fin Z, ∀ x ∈ 𝒳, 0 ≤ L h x)
    (hlip : ∀ j : Fin K, ∀ h : Fin Z, ∀ x ∈ 𝒳, ∀ θ ∈ Dcell j,
      g h x (htheta j) - g h x θ ≤ L h x * dist (htheta j) θ) :
    IsRelaxationBound 𝒳 Dcell g htheta (lipschitzRelaxationBound Dcell L) := by
  have hbddAbove : ∀ j : Fin K, BddAbove ((fun θ ↦ dist (htheta j) θ) '' Dcell j) := fun j ↦ by
    obtain ⟨C, hC⟩ := (hbdd j).subset_closedBall (htheta j)
    refine ⟨C, ?_⟩; rintro _ ⟨θ, hθ, rfl⟩; simpa [Metric.mem_closedBall, dist_comm] using hC hθ
  refine ⟨fun j h x hx ↦ ?_, fun j h x hx θ hθ ↦ ?_⟩
  · obtain ⟨θ₀, hθ₀⟩ := hne j
    exact mul_nonneg (hL_nonneg h x hx)
      (dist_nonneg.trans (le_csSup (hbddAbove j) ⟨θ₀, hθ₀, rfl⟩))
  · exact (hlip j h x hx θ hθ).trans
      (mul_le_mul_of_nonneg_left (le_csSup (hbddAbove j) ⟨θ, hθ, rfl⟩) (hL_nonneg h x hx))

/-- Relaxed cell-satisfaction predicate $\bigvee_{h=1}^Z (g_h(x, \hat{\theta}^{(j)}) \le
\gamma^{(j)}_h(x, \hat{\theta}^{(j)}))$. -/
def IsCellRelaxedSatisfied (htheta : Fin K → Y) (γ : Fin K → Fin Z → X → Y → ℝ)
    (g : Fin Z → X → Y → ℝ) (x : X) (j : Fin K) : Prop :=
  ∃ h : Fin Z, g h x (htheta j) ≤ γ j h x (htheta j)

/-- Definitional equivalence for `IsCellRelaxedSatisfied`. -/
theorem isCellRelaxedSatisfied_def (htheta : Fin K → Y) (γ : Fin K → Fin Z → X → Y → ℝ)
    (g : Fin Z → X → Y → ℝ) (x : X) (j : Fin K) :
    IsCellRelaxedSatisfied htheta γ g x j ↔ ∃ h : Fin Z, g h x (htheta j) ≤ γ j h x (htheta j) :=
  Iff.rfl

/-- Feasible set $\mathcal{F}_{\mathrm{RP}_\varepsilon}$ of the relaxed auxiliary problem
$\mathrm{RP}_\varepsilon$. -/
def relaxedFeasibleSet (𝒳 : Set X) (htheta : Fin K → Y) (hp : Fin K → ℝ) (g : Fin Z → X → Y → ℝ)
    (γ : Fin K → Fin Z → X → Y → ℝ) (ε : ℝ) : Set X :=
  {x ∈ 𝒳 | 1 - ε ≤ ∑ j : Fin K, {j | IsCellRelaxedSatisfied htheta γ g x j}.indicator hp j}

/-- Definitional equation for `relaxedFeasibleSet`. -/
theorem relaxedFeasibleSet_def (𝒳 : Set X) (htheta : Fin K → Y) (hp : Fin K → ℝ)
    (g : Fin Z → X → Y → ℝ) (γ : Fin K → Fin Z → X → Y → ℝ) (ε : ℝ) :
    relaxedFeasibleSet 𝒳 htheta hp g γ ε =
      {x ∈ 𝒳 | 1 - ε ≤ ∑ j : Fin K, {j | IsCellRelaxedSatisfied htheta γ g x j}.indicator hp j} :=
  rfl

/-- Conditional-sum membership characterization for `relaxedFeasibleSet`. -/
@[simp, grind =]
theorem mem_relaxedFeasibleSet_iff (𝒳 : Set X) (htheta : Fin K → Y) (hp : Fin K → ℝ)
    (g : Fin Z → X → Y → ℝ) (γ : Fin K → Fin Z → X → Y → ℝ) (ε : ℝ) (x : X)
    [DecidablePred (IsCellRelaxedSatisfied htheta γ g x)] :
    x ∈ relaxedFeasibleSet 𝒳 htheta hp g γ ε ↔
      x ∈ 𝒳 ∧ 1 - ε ≤ ∑ j : Fin K, if IsCellRelaxedSatisfied htheta γ g x j then hp j else 0 := by
  simp only [relaxedFeasibleSet_def, Set.mem_sep_iff]
  have heq : (∑ j : Fin K, {j | IsCellRelaxedSatisfied htheta γ g x j}.indicator hp j) =
      ∑ j : Fin K, if IsCellRelaxedSatisfied htheta γ g x j then hp j else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases h : IsCellRelaxedSatisfied htheta γ g x j <;> simp [h]
  rw [heq]

/-- Every relaxed-feasible point belongs to `𝒳`. -/
theorem relaxedFeasibleSet_subset (𝒳 : Set X) (htheta : Fin K → Y) (hp : Fin K → ℝ)
    (g : Fin Z → X → Y → ℝ) (γ : Fin K → Fin Z → X → Y → ℝ) (ε : ℝ) :
    relaxedFeasibleSet 𝒳 htheta hp g γ ε ⊆ 𝒳 := fun _ hx ↦ hx.1

/-- Monotonicity of `relaxedFeasibleSet` in the risk parameter `ε`. -/
theorem relaxedFeasibleSet_mono (𝒳 : Set X) (htheta : Fin K → Y) (hp : Fin K → ℝ)
    (g : Fin Z → X → Y → ℝ) (γ : Fin K → Fin Z → X → Y → ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    relaxedFeasibleSet 𝒳 htheta hp g γ ε₁ ⊆ relaxedFeasibleSet 𝒳 htheta hp g γ ε₂ :=
  fun _ ⟨hx, hs⟩ ↦ ⟨hx, by linarith⟩

/-- Deterministic inclusion `partitionFeasibleSet ⊆ relaxedFeasibleSet` when `hp ≥ 0`, cells are
nonempty, and `IsRelaxationBound` holds. -/
theorem partitionFeasibleSet_subset_relaxedFeasibleSet (𝒳 : Set X) {Dcell : Fin K → Set Y}
    (hne : ∀ j : Fin K, (Dcell j).Nonempty) {hp : Fin K → ℝ} (hhp : ∀ j : Fin K, 0 ≤ hp j)
    (htheta : Fin K → Y) (g : Fin Z → X → Y → ℝ) (γ : Fin K → Fin Z → X → Y → ℝ)
    (hγ : IsRelaxationBound 𝒳 Dcell g htheta γ) (ε : ℝ) :
    partitionFeasibleSet 𝒳 Dcell hp g ε ⊆ relaxedFeasibleSet 𝒳 htheta hp g γ ε := by
  classical
  intro x hx_mem
  obtain ⟨hx, hfeas⟩ := (mem_partitionFeasibleSet_iff 𝒳 Dcell hp g ε x).mp hx_mem
  rw [mem_relaxedFeasibleSet_iff]
  refine ⟨hx, hfeas.trans (Finset.sum_le_sum fun j _ ↦ ?_)⟩
  by_cases hrob : IsCellRobustSatisfied Dcell g x j
  · rw [ite_eq_left hrob]; obtain ⟨h, hh⟩ := hrob; obtain ⟨θ₀, hθ₀⟩ := hne j
    have hrel : IsCellRelaxedSatisfied htheta γ g x j :=
      ⟨h, by linarith [hh θ₀ hθ₀, hγ.sub_le j h x hx θ₀ hθ₀]⟩
    rw [ite_eq_left hrel]
  · rw [ite_eq_right hrob]; split_ifs <;> [exact hhp j; rfl]

/-- Optimal value $J^\star_{\mathrm{RP}_\varepsilon}$ of $\mathrm{RP}_\varepsilon$. -/
def relaxedOptVal (𝒳 : Set X) (hp : Fin K → ℝ) (htheta : Fin K → Y) (J : X → Y → ℝ)
    (g : Fin Z → X → Y → ℝ) (γ : Fin K → Fin Z → X → Y → ℝ) (ε : ℝ) : ℝ :=
  sInf (partitionObj hp htheta J '' relaxedFeasibleSet 𝒳 htheta hp g γ ε)

/-- Definitional equation for `relaxedOptVal`. -/
theorem relaxedOptVal_def (𝒳 : Set X) (hp : Fin K → ℝ) (htheta : Fin K → Y) (J : X → Y → ℝ)
    (g : Fin Z → X → Y → ℝ) (γ : Fin K → Fin Z → X → Y → ℝ) (ε : ℝ) :
    relaxedOptVal 𝒳 hp htheta J g γ ε =
      sInf (partitionObj hp htheta J '' relaxedFeasibleSet 𝒳 htheta hp g γ ε) := rfl

/-- Nonnegativity of `relaxedOptVal` for nonnegative weights `hp` and nonnegative `J` on `𝒳`. -/
theorem relaxedOptVal_nonneg (𝒳 : Set X) {hp : Fin K → ℝ} (htheta : Fin K → Y) {J : X → Y → ℝ}
    (g : Fin Z → X → Y → ℝ) (γ : Fin K → Fin Z → X → Y → ℝ) (ε : ℝ) (hhp : ∀ j, 0 ≤ hp j)
    (hJ : ∀ x ∈ 𝒳, ∀ j, 0 ≤ J x (htheta j)) : 0 ≤ relaxedOptVal 𝒳 hp htheta J g γ ε := by
  rw [relaxedOptVal_def]; refine Real.sInf_nonneg ?_
  rintro _ ⟨x, hx, rfl⟩; exact partitionObj_nonneg hhp (hJ x hx.1)

/-- Increasing the risk parameter `ε` decreases or preserves `relaxedOptVal`. -/
theorem relaxedOptVal_anti (𝒳 : Set X) (hp : Fin K → ℝ) (htheta : Fin K → Y) (J : X → Y → ℝ)
    (g : Fin Z → X → Y → ℝ) (γ : Fin K → Fin Z → X → Y → ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (hne : (relaxedFeasibleSet 𝒳 htheta hp g γ ε₁).Nonempty)
    (hbdd : BddBelow (partitionObj hp htheta J '' relaxedFeasibleSet 𝒳 htheta hp g γ ε₂)) :
    relaxedOptVal 𝒳 hp htheta J g γ ε₂ ≤ relaxedOptVal 𝒳 hp htheta J g γ ε₁ :=
  csInf_le_csInf hbdd (hne.image _) (Set.image_mono (relaxedFeasibleSet_mono 𝒳 htheta hp g γ hε))

/-- Multidimensional relaxation growth-bound condition for vector-valued branch constraints. -/
structure IsMultiRelaxationBound {L : Fin Z → ℕ} (𝒳 : Set X) (Dcell : Fin K → Set Y)
    (gm : ∀ h : Fin Z, Fin (L h) → X → Y → ℝ) (htheta : Fin K → Y)
    (γm : ∀ (_ : Fin K) (h : Fin Z), Fin (L h) → X → Y → ℝ) : Prop where
  nonneg : ∀ (j : Fin K) (h : Fin Z) (l : Fin (L h)), ∀ x ∈ 𝒳, 0 ≤ γm j h l x (htheta j)
  sub_le : ∀ (j : Fin K) (h : Fin Z) (l : Fin (L h)), ∀ x ∈ 𝒳, ∀ θ ∈ Dcell j,
    gm h l x (htheta j) - gm h l x θ ≤ γm j h l x (htheta j)

/-- Feasible set $\mathcal{F}_{\mathrm{RP}_\varepsilon}$ for multidimensional constraints. -/
def multiRelaxedFeasibleSet {L : Fin Z → ℕ} (𝒳 : Set X) (htheta : Fin K → Y) (hp : Fin K → ℝ)
    (gm : ∀ h : Fin Z, Fin (L h) → X → Y → ℝ)
    (γm : ∀ (_ : Fin K) (h : Fin Z), Fin (L h) → X → Y → ℝ) (ε : ℝ) : Set X :=
  {x ∈ 𝒳 | 1 - ε ≤ ∑ j : Fin K,
    {j | ∃ h : Fin Z, ∀ l : Fin (L h), gm h l x (htheta j) ≤ γm j h l x (htheta j)}.indicator hp j}

/-- Conditional-sum membership characterization for `multiRelaxedFeasibleSet`. -/
@[simp, grind =]
theorem mem_multiRelaxedFeasibleSet_iff {L : Fin Z → ℕ} (𝒳 : Set X) (htheta : Fin K → Y)
    (hp : Fin K → ℝ) (gm : ∀ h : Fin Z, Fin (L h) → X → Y → ℝ)
    (γm : ∀ (_ : Fin K) (h : Fin Z), Fin (L h) → X → Y → ℝ) (ε : ℝ) (x : X)
    [DecidablePred fun j ↦
      ∃ h : Fin Z, ∀ l : Fin (L h), gm h l x (htheta j) ≤ γm j h l x (htheta j)] :
    x ∈ multiRelaxedFeasibleSet 𝒳 htheta hp gm γm ε ↔
      x ∈ 𝒳 ∧ 1 - ε ≤ ∑ j : Fin K,
        if ∃ h : Fin Z, ∀ l : Fin (L h), gm h l x (htheta j) ≤ γm j h l x (htheta j) then hp j
        else 0 := by
  simp only [multiRelaxedFeasibleSet, Set.mem_sep_iff]
  have heq : (∑ j : Fin K,
      {j | ∃ h : Fin Z, ∀ l : Fin (L h), gm h l x (htheta j) ≤ γm j h l x (htheta j)}.indicator
        hp j) = ∑ j : Fin K,
        if ∃ h : Fin Z, ∀ l : Fin (L h), gm h l x (htheta j) ≤ γm j h l x (htheta j) then hp j
        else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases h : ∃ h : Fin Z, ∀ l : Fin (L h), gm h l x (htheta j) ≤ γm j h l x (htheta j) <;>
        simp [h]
  rw [heq]

/-- Optimal value $J^\star_{\mathrm{RP}_\varepsilon}$ of the multidimensional relaxed problem. -/
def multiRelaxedOptVal {L : Fin Z → ℕ} (𝒳 : Set X) (hp : Fin K → ℝ) (htheta : Fin K → Y)
    (J : X → Y → ℝ) (gm : ∀ h : Fin Z, Fin (L h) → X → Y → ℝ)
    (γm : ∀ (_ : Fin K) (h : Fin Z), Fin (L h) → X → Y → ℝ) (ε : ℝ) : ℝ :=
  sInf (partitionObj hp htheta J '' multiRelaxedFeasibleSet 𝒳 htheta hp gm γm ε)

end RelaxedDefs

/-- Deterministic outer-inclusion bridge for multidimensional constraints. -/
theorem chanceFeasibleSet_subset_multiRelaxedFeasibleSet_of_maxSubsetProbError_le
    {N K Z : ℕ} [NeZero Z] {L : Fin Z → ℕ} [∀ h, NeZero (L h)] {X Y : Type*}
    [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (𝒳 : Set X) {Θ D : Set Y}
    {Dcell : Fin K → Set Y} (hpart : IsUncertaintyPartition P Θ D Dcell)
    (gm : ∀ h : Fin Z, Fin (L h) → X → Y → ℝ) {htheta : Fin K → Y}
    {γm : ∀ (_ : Fin K) (h : Fin Z), Fin (L h) → X → Y → ℝ}
    (hγ : IsMultiRelaxationBound 𝒳 Dcell gm htheta γm) (ε δ : ℝ) {θs : Fin N → Y}
    (herr : maxSubsetProbError P Dcell θs ≤ δ) :
    chanceFeasibleSet P 𝒳 (minConstraint (fun h ↦ maxConstraint (gm h))) ε ⊆
      multiRelaxedFeasibleSet 𝒳 htheta (empiricalCellProb Dcell θs) gm γm (ε + δ) := by
  classical
  intro x ⟨hx, hfeas⟩
  rw [mem_multiRelaxedFeasibleSet_iff]; refine ⟨hx, ?_⟩
  let P_rel : Fin K → Prop := fun j ↦
    ∃ h : Fin Z, ∀ l : Fin (L h), gm h l x (htheta j) ≤ γm j h l x (htheta j)
  let Ex : Set Y := {θ | minConstraint (fun h ↦ maxConstraint (gm h)) x θ ≤ 0}
  let Jx : Finset (Fin K) := Finset.univ.filter P_rel
  have hsum_true : ∑ j ∈ Jx, P.real (Dcell j) =
      ∑ j : Fin K, if P_rel j then P.real (Dcell j) else 0 :=
    Finset.sum_filter P_rel (fun j ↦ P.real (Dcell j))
  have hEx_le : P.real Ex ≤ ∑ j ∈ Jx, P.real (Dcell j) := by
    rw [hpart.measureReal_eq_sum_inter Ex, hsum_true]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hrel : P_rel j
    · rw [ite_eq_left hrel]; exact measureReal_mono Set.inter_subset_right
    · rw [ite_eq_right hrel]
      have hempty : Ex ∩ Dcell j = ∅ := by
        ext θ; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hθE, hθD⟩
        obtain ⟨h, hh⟩ := (minConstraint_maxConstraint_le_zero_iff gm x θ).mp hθE
        dsimp only [P_rel] at hrel; push Not at hrel; obtain ⟨l, hl⟩ := hrel h
        linarith [hh l, hγ.sub_le j h l x hx θ hθD]
      simp [hempty]
  have herr_Jx := (maxSubsetProbError_le_iff P Dcell θs δ).mp herr Jx
  have hdiff : ∑ j ∈ Jx, P.real (Dcell j) - ∑ j ∈ Jx, empiricalCellProb Dcell θs j ≤ δ := by
    have hle := le_of_abs_le herr_Jx; rw [Finset.sum_sub_distrib] at hle; exact hle
  have hsum_emp : (∑ j : Fin K, if P_rel j then empiricalCellProb Dcell θs j else 0) =
      ∑ j ∈ Jx, empiricalCellProb Dcell θs j := (Finset.sum_filter P_rel _).symm
  change 1 - (ε + δ) ≤ ∑ j : Fin K, if P_rel j then empiricalCellProb Dcell θs j else 0
  rw [hsum_emp]; linarith

/-- Deterministic outer-inclusion bridge for scalar branch constraints. -/
theorem chanceFeasibleSet_subset_relaxedFeasibleSet_of_maxSubsetProbError_le
    {N K Z : ℕ} [NeZero Z] {X Y : Type*} [MeasurableSpace Y] (P : Measure Y)
    [IsProbabilityMeasure P] (𝒳 : Set X) {Θ D : Set Y} {Dcell : Fin K → Set Y}
    (hpart : IsUncertaintyPartition P Θ D Dcell) (g : Fin Z → X → Y → ℝ) {htheta : Fin K → Y}
    {γ : Fin K → Fin Z → X → Y → ℝ} (hγ : IsRelaxationBound 𝒳 Dcell g htheta γ) (ε δ : ℝ)
    {θs : Fin N → Y} (herr : maxSubsetProbError P Dcell θs ≤ δ) :
    chanceFeasibleSet P 𝒳 (minConstraint g) ε ⊆
      relaxedFeasibleSet 𝒳 htheta (empiricalCellProb Dcell θs) g γ (ε + δ) := by
  classical
  have hmulti : IsMultiRelaxationBound (L := fun _ ↦ 1) 𝒳 Dcell (fun h _ ↦ g h) htheta
      (fun j h _ ↦ γ j h) :=
    ⟨fun j h _ x hx ↦ hγ.nonneg j h x hx, fun j h _ x hx θ hθ ↦ hγ.sub_le j h x hx θ hθ⟩
  have hsub := chanceFeasibleSet_subset_multiRelaxedFeasibleSet_of_maxSubsetProbError_le
    P 𝒳 hpart (fun h (_ : Fin 1) ↦ g h) hmulti ε δ herr
  have hmax_eq : (fun h ↦ maxConstraint (fun (_ : Fin 1) ↦ g h)) = g := by
    ext h x θ; simp [maxConstraint_def]
  have hrel_eq : multiRelaxedFeasibleSet (L := fun _ ↦ 1) 𝒳 htheta
      (empiricalCellProb Dcell θs) (fun h _ ↦ g h) (fun j h _ ↦ γ j h) (ε + δ) =
      relaxedFeasibleSet 𝒳 htheta (empiricalCellProb Dcell θs) g γ (ε + δ) := by
    ext x; simp only [mem_multiRelaxedFeasibleSet_iff, mem_relaxedFeasibleSet_iff,
      isCellRelaxedSatisfied_def, Fin.forall_fin_one]
  rwa [hmax_eq, hrel_eq] at hsub

/-- **Joint probabilistic inner-and-outer inclusion**: under an uncertainty partition,
`HasSampleComplexity N K δ β`, and representatives `htheta θs` and relaxation bounds `γ θs`
satisfying `IsRelaxationBound`, the sandwich inclusion
`partitionFeasibleSet ... (ε - δ) ⊆ chanceFeasibleSet ... ε ⊆ relaxedFeasibleSet ... (ε + δ)` holds
jointly with product probability at least `1 - β`. -/
theorem probabilistic_feasibility_and_relaxation_inclusion
    {N K Z : ℕ} [NeZero Z] {X Y : Type*} [MeasurableSpace Y] (P : Measure Y)
    [IsProbabilityMeasure P] (𝒳 : Set X) {Θ D : Set Y} {Dcell : Fin K → Set Y}
    (hpart : IsUncertaintyPartition P Θ D Dcell) (g : Fin Z → X → Y → ℝ)
    (htheta : (Fin N → Y) → Fin K → Y) (γ : (Fin N → Y) → Fin K → Fin Z → X → Y → ℝ)
    (hγ : ∀ θs : Fin N → Y, IsRelaxationBound 𝒳 Dcell g (htheta θs) (γ θs))
    (ε : ℝ) {δ β : ℝ} (hδ0 : 0 < δ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsample : HasSampleComplexity N K δ β) :
    1 - β ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
      {θs | partitionFeasibleSet 𝒳 Dcell (empiricalCellProb Dcell θs) g (ε - δ) ⊆
          chanceFeasibleSet P 𝒳 (minConstraint g) ε ∧
        chanceFeasibleSet P 𝒳 (minConstraint g) ε ⊆
          relaxedFeasibleSet 𝒳 (htheta θs) (empiricalCellProb Dcell θs) g (γ θs) (ε + δ)} :=
  (uniform_subset_prob_concentration P hpart hδ0 hβ0 hβ1 hsample).trans <|
    measureReal_mono fun θs herr ↦
      ⟨partitionFeasibleSet_subset_chanceFeasibleSet_of_maxSubsetProbError_le
          P 𝒳 hpart g ε δ herr,
        chanceFeasibleSet_subset_relaxedFeasibleSet_of_maxSubsetProbError_le
          P 𝒳 hpart g (hγ θs) ε δ herr⟩

/-- **Joint probabilistic inner-and-outer inclusion for multidimensional constraints**. -/
theorem probabilistic_feasibility_and_multiRelaxation_inclusion
    {N K Z : ℕ} [NeZero Z] {L : Fin Z → ℕ} [∀ h, NeZero (L h)] {X Y : Type*}
    [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (𝒳 : Set X) {Θ D : Set Y}
    {Dcell : Fin K → Set Y} (hpart : IsUncertaintyPartition P Θ D Dcell)
    (gm : ∀ h : Fin Z, Fin (L h) → X → Y → ℝ) (htheta : (Fin N → Y) → Fin K → Y)
    (γm : (Fin N → Y) → ∀ (_ : Fin K) (h : Fin Z), Fin (L h) → X → Y → ℝ)
    (hγ : ∀ θs : Fin N → Y, IsMultiRelaxationBound 𝒳 Dcell gm (htheta θs) (γm θs))
    (ε : ℝ) {δ β : ℝ} (hδ0 : 0 < δ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsample : HasSampleComplexity N K δ β) :
    1 - β ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
      {θs | partitionFeasibleSet 𝒳 Dcell (empiricalCellProb Dcell θs)
            (fun h ↦ maxConstraint (gm h)) (ε - δ) ⊆
          chanceFeasibleSet P 𝒳 (minConstraint (fun h ↦ maxConstraint (gm h))) ε ∧
        chanceFeasibleSet P 𝒳 (minConstraint (fun h ↦ maxConstraint (gm h))) ε ⊆
          multiRelaxedFeasibleSet 𝒳 (htheta θs) (empiricalCellProb Dcell θs) gm (γm θs)
            (ε + δ)} :=
  (uniform_subset_prob_concentration P hpart hδ0 hβ0 hβ1 hsample).trans <|
    measureReal_mono fun θs herr ↦
      ⟨partitionFeasibleSet_subset_chanceFeasibleSet_of_maxSubsetProbError_le
          P 𝒳 hpart (fun h ↦ maxConstraint (gm h)) ε δ herr,
        chanceFeasibleSet_subset_multiRelaxedFeasibleSet_of_maxSubsetProbError_le
          P 𝒳 hpart gm (hγ θs) ε δ herr⟩

end FeasibilityAndRelaxation

/-! ### 5. Non-degenerate two-dimensional Euclidean benchmark witness -/

section EuclideanWitness

/-- Non-degenerate two-dimensional Euclidean witness (`n_x = 2`, `n_θ = 2`, `K = 2`, `Z = 2`)
exhibiting a Borel probability measure `P`, strict over-approximation `Θ ⊊ D` with `P (D \ Θ) = 0`,
bounded convex cells `Dcell 0` and `Dcell 1` sharing a nonempty hyperplane segment of `P`-measure
zero, `sampleCellMean`, `lipschitzRelaxationBound`, nonempty chance-feasible set, and joint
inclusion probability at least `9 / 10`. -/
theorem exists_euclidean_partition_feasibility_witness :
    ∃ (N : ℕ) (P : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure P)
      (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) (Θ D : Set (EuclideanSpace ℝ (Fin 2)))
      (Dcell : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)))
      (defaultRep : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (L : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsUncertaintyPartition P Θ D Dcell ∧
      (D \ Θ).Nonempty ∧
      (Dcell 0 ∩ Dcell 1).Nonempty ∧
      (∀ j : Fin 2, Convex ℝ (Dcell j) ∧ Bornology.IsBounded (Dcell j) ∧
        defaultRep j ∈ Dcell j) ∧
      HasSampleComplexity N 2 (1 / 4) (1 / 10) ∧
      (∀ θs : Fin N → EuclideanSpace ℝ (Fin 2),
        (∀ j : Fin 2, sampleCellMean Dcell θs defaultRep j ∈ Dcell j) ∧
        IsRelaxationBound 𝒳 Dcell g (sampleCellMean Dcell θs defaultRep)
          (lipschitzRelaxationBound Dcell L)) ∧
      (chanceFeasibleSet P 𝒳 (minConstraint g) (1 / 2)).Nonempty ∧
      (9 / 10 : ℝ) ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
        {θs | partitionFeasibleSet 𝒳 Dcell (empiricalCellProb Dcell θs) g (1 / 2 - 1 / 4) ⊆
            chanceFeasibleSet P 𝒳 (minConstraint g) (1 / 2) ∧
          chanceFeasibleSet P 𝒳 (minConstraint g) (1 / 2) ⊆
            relaxedFeasibleSet 𝒳 (sampleCellMean Dcell θs defaultRep)
              (empiricalCellProb Dcell θs) g (lipschitzRelaxationBound Dcell L)
              (1 / 2 + 1 / 4)} := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[(-1 / 2 : ℝ), 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ), 0]
  let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac p₀ + ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac p₁
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  let _ : IsProbabilityMeasure P := hP_prob
  let Θ : Set (EuclideanSpace ℝ (Fin 2)) := {p₀, p₁}
  let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let Dcell : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
    ![D ∩ {θ | θ 0 ≤ 0}, D ∩ {θ | 0 ≤ θ 0}]
  let defaultRep : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![p₀, p₁]
  have hp₀_D : p₀ ∈ D := by
    simp only [D, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_one.mpr ?_; simp [Fin.sum_univ_two, p₀]; norm_num
  have hp₁_D : p₁ ∈ D := by
    simp only [D, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_one.mpr ?_; simp [Fin.sum_univ_two, p₁]; norm_num
  have hp₀_cell : p₀ ∈ Dcell 0 := ⟨hp₀_D, by simp [p₀]; norm_num⟩
  have hp₁_cell : p₁ ∈ Dcell 1 := ⟨hp₁_D, by simp [p₁]⟩
  have hpart : IsUncertaintyPartition P Θ D Dcell := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro θ (rfl | rfl) <;> [exact hp₀_D; exact hp₁_D]
    · have hp₀_in : p₀ ∈ Θ := Set.mem_insert p₀ {p₁}
      have hp₁_in : p₁ ∈ Θ := Set.mem_insert_of_mem p₀ rfl
      simp [P, hp₀_in, hp₁_in]
    · intro j; fin_cases j <;> [exact ⟨p₀, hp₀_cell⟩; exact ⟨p₁, hp₁_cell⟩]
    · intro j; fin_cases j
      · exact Metric.isClosed_closedBall.measurableSet.inter
          ((EuclideanSpace.proj 0).continuous.measurable measurableSet_Iic)
      · exact Metric.isClosed_closedBall.measurableSet.inter
          ((EuclideanSpace.proj 0).continuous.measurable measurableSet_Ici)
    · intro i j hij
      have hov : p₀ ∉ Dcell 0 ∩ Dcell 1 ∧ p₁ ∉ Dcell 0 ∩ Dcell 1 := by
        constructor <;> simp [Dcell, p₀, p₁]; norm_num
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp [P, hov.1, hov.2]
      · rw [Set.inter_comm]; simp [P, hov.1, hov.2]
      · exact absurd rfl hij
    · ext θ
      simp only [Set.mem_iUnion, Fin.exists_fin_two, Dcell, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hD ↦ (le_total (θ 0) 0).imp (fun h0 ↦ ⟨hD, h0⟩) (fun h0 ↦ ⟨hD, h0⟩)⟩
  have hdiff_ne : (D \ Θ).Nonempty := by
    refine ⟨0, by simp [D], ?_⟩
    simp only [Θ, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h0 | h1)
    · have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp [p₀] at h; norm_num at h
    · have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h1
      simp [p₁] at h
  have hinter_ne : (Dcell 0 ∩ Dcell 1).Nonempty :=
    ⟨0, ⟨by simp [D], by simp⟩, ⟨by simp [D], by simp⟩⟩
  have hcell_geom : ∀ j : Fin 2,
      Convex ℝ (Dcell j) ∧ Bornology.IsBounded (Dcell j) ∧ defaultRep j ∈ Dcell j := by
    intro j; fin_cases j
    · exact ⟨(convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).inter
        ((convex_Iic (0 : ℝ)).linear_preimage (EuclideanSpace.proj 0).toLinearMap),
        Metric.isBounded_closedBall.subset Set.inter_subset_left, hp₀_cell⟩
    · exact ⟨(convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).inter
        ((convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj 0).toLinearMap),
        Metric.isBounded_closedBall.subset Set.inter_subset_left, hp₁_cell⟩
  let 𝒳 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    ![fun x θ ↦ x 0 + θ 0 - 1, fun x θ ↦ x 1 - θ 0 - 1]
  let L : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
  let N : ℕ := Nat.ceil (((2 : ℝ) * Real.log 2 + Real.log (1 / (1 / 10 : ℝ))) /
    (2 * (1 / 4 : ℝ) ^ 2)) + 1
  have hsample : HasSampleComplexity N 2 (1 / 4) (1 / 10) :=
    HasSampleComplexity.of_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  have hcoord0_le_dist : ∀ u v : EuclideanSpace ℝ (Fin 2), |u 0 - v 0| ≤ dist u v := by
    intro u v; rw [dist_eq_norm, EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    simp only [Fin.isValue, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
      le_add_iff_nonneg_right]
    positivity
  have hrep_and_rel : ∀ θs : Fin N → EuclideanSpace ℝ (Fin 2),
      (∀ j : Fin 2, sampleCellMean Dcell θs defaultRep j ∈ Dcell j) ∧
      IsRelaxationBound 𝒳 Dcell g (sampleCellMean Dcell θs defaultRep)
        (lipschitzRelaxationBound Dcell L) := by
    intro θs
    refine ⟨fun j ↦ sampleCellMean_mem θs (hcell_geom j).1 (hcell_geom j).2.2,
      isRelaxationBound_lipschitzRelaxationBound hpart.cell_nonempty
        (fun j ↦ (hcell_geom j).2.1) (fun _ _ _ ↦ zero_le_one) fun j h x _ θ _ ↦ ?_⟩
    rw [one_mul]; fin_cases h
    · have hsub : g 0 x (sampleCellMean Dcell θs defaultRep j) - g 0 x θ =
          sampleCellMean Dcell θs defaultRep j 0 - θ 0 := by simp [g]
      exact hsub ▸ (le_abs_self _).trans (hcoord0_le_dist _ _)
    · have hsub : g 1 x (sampleCellMean Dcell θs defaultRep j) - g 1 x θ =
          -(sampleCellMean Dcell θs defaultRep j 0 - θ 0) := by simp [g]
      exact hsub ▸ (neg_le_abs _).trans (hcoord0_le_dist _ _)
  have hfeas_ne : (chanceFeasibleSet P 𝒳 (minConstraint g) (1 / 2)).Nonempty := by
    refine ⟨0, by simp [𝒳], ?_⟩
    have huniv_sub : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        {θ | minConstraint g 0 θ ≤ 0} ∪ Dᶜ := fun θ _ ↦ by
      by_cases hD : θ ∈ D
      · left
        have hb : ‖θ‖ ≤ 1 := by simpa [D, Metric.mem_closedBall] using hD
        have h0 : |θ 0| ≤ 1 := by
          simpa using (hcoord0_le_dist θ 0).trans (by simpa [dist_zero_right] using hb)
        simp only [Set.mem_ofPred_eq, minConstraint_le_zero_iff]
        refine ⟨0, ?_⟩
        simp only [g, Matrix.cons_val_zero, PiLp.zero_apply, zero_add]
        linarith [(abs_le.mp h0).2]
      · exact Or.inr hD
    have h1 : (1 : ℝ) = P.real Set.univ := (probReal_univ (μ := P)).symm
    have h2 := (measureReal_mono (μ := P) huniv_sub).trans (measureReal_union_le _ _)
    have hD0 : P.real Dᶜ = 0 := by simp [Measure.real, hpart.measure_compl_overapprox]
    rw [hD0, add_zero] at h2
    linarith
  have hinc := probabilistic_feasibility_and_relaxation_inclusion P 𝒳 hpart g
    (fun θs ↦ sampleCellMean Dcell θs defaultRep)
    (fun _ ↦ lipschitzRelaxationBound Dcell L)
    (fun θs ↦ (hrep_and_rel θs).2) (1 / 2) (δ := 1 / 4) (β := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) hsample
  exact ⟨N, P, hP_prob, 𝒳, Θ, D, Dcell, defaultRep, g, L, hpart, hdiff_ne, hinter_ne,
    hcell_geom, hsample, hrep_and_rel, hfeas_ne, by linarith⟩

end EuclideanWitness

end Papers.arxiv_2505_20927
