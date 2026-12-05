module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Victory Idowu,
"On tail dependence parameters for non-continuous and autocorrelated margins",
arXiv:2502.01271 (v1), https://arxiv.org/abs/2502.01271.
Original paper copyright (c) 2025 Victory Idowu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2502.01271/README.md.
-/

public import PaperLib.Probability.Copula.DiagonalTail
public import PaperLib.Statistics.Dependence.Copula.Sklar
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.IdentDistrib

import Mathlib.Probability.IdentDistribIndep

/-!
# Copula Preliminaries, Conditional-Quantile Tail Dependence, and Auto-Tail Dependence

This module formalizes the conditional-quantile tail dependence and auto-tail-dependence
preliminaries in Section 2 (`\label{sec:c1b-copulatheory-taildependence}`) of Victory Idowu,
*On tail dependence parameters for non-continuous and autocorrelated margins*
(`arXiv:2502.01271v1`):

1. **Conditional-quantile upper and lower tail dependence** (`condUpperTailQuotient`,
   `condLowerTailQuotient`, `HasCondUpperTailDep`, `HasCondLowerTailDep`): conditional
   exceedance and sublevel probabilities at quantile level `t`, limit predicates guarded against
   measure-zero conditioning events, `[0, 1]` bounds, uniqueness, joint-law invariance, and
   exact Sklar copula identities for continuous (atomless) marginals matching Equations (1)–(2).
2. **Auto-tail-dependence function and parameter** (`autoTailDepFun`, `HasAutoTailDep`):
   lagged upper quantile exceedance conditional probabilities along `X : ℕ → Ω → ℝ`, shift
   invariance under stationary lagged pairs and i.i.d. sequences, and vanishing positive-lag
   auto-tail dependence for atomless i.i.d. sequences.

## Main declarations

* `Papers.«arxiv-2502.01271».condUpperTailQuotient`,
  `Papers.«arxiv-2502.01271».condLowerTailQuotient`,
  `Papers.«arxiv-2502.01271».HasCondUpperTailDep`,
  `Papers.«arxiv-2502.01271».HasCondLowerTailDep`: conditional-quantile tail quotients and
  guarded tail-dependence predicates.
* `Papers.«arxiv-2502.01271».measureReal_quantile_lt_of_noAtoms`,
  `Papers.«arxiv-2502.01271».measureReal_le_quantile_of_noAtoms`,
  `Papers.«arxiv-2502.01271».condUpperTailQuotient_eq_two_sub`,
  `Papers.«arxiv-2502.01271».condUpperTailQuotient_eq_upperTailQuotient`,
  `Papers.«arxiv-2502.01271».condLowerTailQuotient_eq_div`,
  `Papers.«arxiv-2502.01271».condLowerTailQuotient_eq_lowerTailQuotient`,
  `Papers.«arxiv-2502.01271».hasCondUpperTailDep_iff_hasUpperTailDep_sklarCopula`,
  `Papers.«arxiv-2502.01271».hasCondLowerTailDep_iff_hasLowerTailDep_sklarCopula`:
  conditioning-event masses, exact copula representations, and limit equivalences.
* `Papers.«arxiv-2502.01271».autoTailDepFun`, `Papers.«arxiv-2502.01271».HasAutoTailDep`,
  `Papers.«arxiv-2502.01271».autoTailDepFun_eq_condUpperTailQuotient`,
  `Papers.«arxiv-2502.01271».autoTailDepFun_eq_of_identDistrib_pair`,
  `Papers.«arxiv-2502.01271».hasAutoTailDep_iff_of_identDistrib_pair`,
  `Papers.«arxiv-2502.01271».autoTailDepFun_eq_of_iid`,
  `Papers.«arxiv-2502.01271».hasAutoTailDep_zero_of_iid`: auto-tail-dependence function, parameter,
  shift invariance, and atomless i.i.d. vanishing.

## Source correspondence

* Section 2 (`\label{sec:c1b-copulatheory-taildependence}`), Definition 1 (`main.tex:72-81`) and
  Definition 2 (`main.tex:84-89`) of `arXiv:2502.01271v1`: represented via
  `ProbabilityTheory.Copula` and `ProbabilityTheory.Copula.rectVol`.
* Section 2, Equations (1) and (2) (`main.tex:95-103`) of `arXiv:2502.01271v1`:
  `condUpperTailQuotient`, `condLowerTailQuotient`, `HasCondUpperTailDep`, `HasCondLowerTailDep`,
  `measureReal_quantile_lt_of_noAtoms`, `measureReal_le_quantile_of_noAtoms`,
  `condUpperTailQuotient_eq_two_sub`, `condUpperTailQuotient_eq_upperTailQuotient`,
  `condLowerTailQuotient_eq_div`, `condLowerTailQuotient_eq_lowerTailQuotient`,
  `hasCondUpperTailDep_iff_hasUpperTailDep_sklarCopula`, and
  `hasCondLowerTailDep_iff_hasLowerTailDep_sklarCopula`.
* Section 2, Definition 3 (`main.tex:106-115`) of `arXiv:2502.01271v1`: `autoTailDepFun`,
  `HasAutoTailDep`, `autoTailDepFun_eq_condUpperTailQuotient`,
  `autoTailDepFun_eq_of_identDistrib_pair`, `hasAutoTailDep_iff_of_identDistrib_pair`,
  `autoTailDepFun_eq_of_iid`, and `hasAutoTailDep_zero_of_iid`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2502_01271

private lemma aemeasurable_of_nullSingletonClass_map {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (hμ : μ ≠ 0) {X : Ω → ℝ} [NullSingletonClass (μ.map X)] :
    AEMeasurable X μ := by
  by_contra hX
  have hdir := Measure.map_of_not_aemeasurable_of_ne_zero hX hμ
  have h1 : (μ.map X) {Classical.ofNonempty} = 1 := by simp [hdir]
  exact one_ne_zero (h1.symm.trans (measure_singleton _))

scoped instance instNullSingletonClassFstMapPair
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)] :
    NullSingletonClass (μ.map fun ω ↦ (X ω, Y ω)).fst := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [Measure.map_zero, Measure.fst, Measure.map_zero]; exact ⟨fun _ ↦ rfl⟩
  · have hfst : (μ.map fun ω ↦ (X ω, Y ω)).fst = μ.map X := by
      rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        ((aemeasurable_of_nullSingletonClass_map hμ).prodMk
          (aemeasurable_of_nullSingletonClass_map hμ))]; rfl
    rw [hfst]; infer_instance

scoped instance instNullSingletonClassSndMapPair
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)] :
    NullSingletonClass (μ.map fun ω ↦ (X ω, Y ω)).snd := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [Measure.map_zero, Measure.snd, Measure.map_zero]; exact ⟨fun _ ↦ rfl⟩
  · have hsnd : (μ.map fun ω ↦ (X ω, Y ω)).snd = μ.map Y := by
      rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
        ((aemeasurable_of_nullSingletonClass_map hμ).prodMk
          (aemeasurable_of_nullSingletonClass_map hμ))]; rfl
    rw [hsnd]; infer_instance

/-! ### 1. Conditional-Quantile Upper and Lower Tail Dependence -/

section CondTailDependence

/-- Conditional-quantile upper tail quotient `ℙ(Y > G⁻¹(t) | X > F⁻¹(t))` under `μ` at level `t`. -/
def condUpperTailQuotient {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ)
    (t : ℝ) : ℝ :=
  (ProbabilityTheory.cond μ {ω | (μ.map X).quantile t < X ω}).real
    {ω | (μ.map Y).quantile t < Y ω}

/-- Definitional unfolding of `condUpperTailQuotient`. -/
theorem condUpperTailQuotient_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ)
    (t : ℝ) : condUpperTailQuotient μ X Y t =
      (ProbabilityTheory.cond μ {ω | (μ.map X).quantile t < X ω}).real
        {ω | (μ.map Y).quantile t < Y ω} := (rfl)

/-- Conditional-quantile lower tail quotient `ℙ(Y ≤ G⁻¹(t) | X ≤ F⁻¹(t))` under `μ` at level `t`. -/
def condLowerTailQuotient {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ)
    (t : ℝ) : ℝ :=
  (ProbabilityTheory.cond μ {ω | X ω ≤ (μ.map X).quantile t}).real
    {ω | Y ω ≤ (μ.map Y).quantile t}

/-- Definitional unfolding of `condLowerTailQuotient`. -/
theorem condLowerTailQuotient_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ)
    (t : ℝ) : condLowerTailQuotient μ X Y t =
      (ProbabilityTheory.cond μ {ω | X ω ≤ (μ.map X).quantile t}).real
        {ω | Y ω ≤ (μ.map Y).quantile t} := (rfl)

/-- Predicate asserting that `(X, Y)` under `μ` has conditional-quantile upper tail-dependence
parameter `c`, with positive conditioning-event mass eventually as `t → 1⁻`. -/
def HasCondUpperTailDep {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ)
    (c : ℝ) : Prop :=
  (∀ᶠ t in 𝓝[<] (1 : ℝ), μ {ω | (μ.map X).quantile t < X ω} ≠ 0) ∧
    Tendsto (condUpperTailQuotient μ X Y) (𝓝[<] 1) (𝓝 c)

/-- Definitional unfolding of `HasCondUpperTailDep`. -/
theorem hasCondUpperTailDep_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ)
    (c : ℝ) : HasCondUpperTailDep μ X Y c =
      ((∀ᶠ t in 𝓝[<] (1 : ℝ), μ {ω | (μ.map X).quantile t < X ω} ≠ 0) ∧
        Tendsto (condUpperTailQuotient μ X Y) (𝓝[<] 1) (𝓝 c)) := (rfl)

@[simp, grind =]
theorem hasCondUpperTailDep_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}
    {c : ℝ} : HasCondUpperTailDep μ X Y c ↔
      (∀ᶠ t in 𝓝[<] (1 : ℝ), μ {ω | (μ.map X).quantile t < X ω} ≠ 0) ∧
        Tendsto (condUpperTailQuotient μ X Y) (𝓝[<] 1) (𝓝 c) := Iff.rfl

/-- Predicate asserting that `(X, Y)` under `μ` has conditional-quantile lower tail-dependence
parameter `c`, with positive conditioning-event mass eventually as `t → 0⁺`. -/
def HasCondLowerTailDep {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ)
    (c : ℝ) : Prop :=
  (∀ᶠ t in 𝓝[>] (0 : ℝ), μ {ω | X ω ≤ (μ.map X).quantile t} ≠ 0) ∧
    Tendsto (condLowerTailQuotient μ X Y) (𝓝[>] 0) (𝓝 c)

/-- Definitional unfolding of `HasCondLowerTailDep`. -/
theorem hasCondLowerTailDep_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ)
    (c : ℝ) : HasCondLowerTailDep μ X Y c =
      ((∀ᶠ t in 𝓝[>] (0 : ℝ), μ {ω | X ω ≤ (μ.map X).quantile t} ≠ 0) ∧
        Tendsto (condLowerTailQuotient μ X Y) (𝓝[>] 0) (𝓝 c)) := (rfl)

@[simp, grind =]
theorem hasCondLowerTailDep_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}
    {c : ℝ} : HasCondLowerTailDep μ X Y c ↔
      (∀ᶠ t in 𝓝[>] (0 : ℝ), μ {ω | X ω ≤ (μ.map X).quantile t} ≠ 0) ∧
        Tendsto (condLowerTailQuotient μ X Y) (𝓝[>] 0) (𝓝 c) := Iff.rfl

/-- Uniqueness of the conditional-quantile upper tail-dependence parameter when it exists. -/
theorem HasCondUpperTailDep.unique {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {c₁ c₂ : ℝ} (h₁ : HasCondUpperTailDep μ X Y c₁)
    (h₂ : HasCondUpperTailDep μ X Y c₂) : c₁ = c₂ := tendsto_nhds_unique h₁.2 h₂.2

/-- Uniqueness of the conditional-quantile lower tail-dependence parameter when it exists. -/
theorem HasCondLowerTailDep.unique {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {c₁ c₂ : ℝ} (h₁ : HasCondLowerTailDep μ X Y c₁)
    (h₂ : HasCondLowerTailDep μ X Y c₂) : c₁ = c₂ := tendsto_nhds_unique h₁.2 h₂.2

private lemma cond_real_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (s t : Set Ω) :
    (ProbabilityTheory.cond μ s).real t ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨measureReal_nonneg, ?_⟩
  rcases eq_zero_or_isProbabilityMeasure (ProbabilityTheory.cond μ s) with h0 | hprob
  · rw [h0, measureReal_zero]; exact zero_le_one
  · exact measureReal_le_one

/-- Every conditional-quantile upper tail quotient lies in `[0, 1]`. -/
theorem condUpperTailQuotient_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ) (t : ℝ) : condUpperTailQuotient μ X Y t ∈ Set.Icc (0 : ℝ) 1 :=
  cond_real_mem_Icc μ _ _

/-- Every conditional-quantile lower tail quotient lies in `[0, 1]`. -/
theorem condLowerTailQuotient_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ) (t : ℝ) : condLowerTailQuotient μ X Y t ∈ Set.Icc (0 : ℝ) 1 :=
  cond_real_mem_Icc μ _ _

/-- Every conditional-quantile upper tail-dependence parameter lies in `[0, 1]`. -/
theorem HasCondUpperTailDep.mem_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {c : ℝ} (h : HasCondUpperTailDep μ X Y c) : c ∈ Set.Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto h.2 (Eventually.of_forall (condUpperTailQuotient_mem_Icc μ X Y))

/-- Every conditional-quantile lower tail-dependence parameter lies in `[0, 1]`. -/
theorem HasCondLowerTailDep.mem_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {c : ℝ} (h : HasCondLowerTailDep μ X Y c) : c ∈ Set.Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto h.2 (Eventually.of_forall (condLowerTailQuotient_mem_Icc μ X Y))

private lemma cond_real_preimage_eq_of_identDistrib {Ω₁ Ω₂ β : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace β]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {f₁ : Ω₁ → β} {f₂ : Ω₂ → β}
    (h : IdentDistrib f₁ f₂ μ₁ μ₂) {A B : Set β} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (ProbabilityTheory.cond μ₁ (f₁ ⁻¹' A)).real (f₁ ⁻¹' B) =
      (ProbabilityTheory.cond μ₂ (f₂ ⁻¹' A)).real (f₂ ⁻¹' B) := by
  have hm₁B : NullMeasurableSet (f₁ ⁻¹' B) (μ₁.restrict (f₁ ⁻¹' A)) :=
    (h.aemeasurable_fst.nullMeasurable hB).mono Measure.restrict_le_self
  have hm₂B : NullMeasurableSet (f₂ ⁻¹' B) (μ₂.restrict (f₂ ⁻¹' A)) :=
    (h.aemeasurable_snd.nullMeasurable hB).mono Measure.restrict_le_self
  have h1 : (ProbabilityTheory.cond μ₁ (f₁ ⁻¹' A)) (f₁ ⁻¹' B) =
      (μ₁ (f₁ ⁻¹' A))⁻¹ * μ₁ (f₁ ⁻¹' (A ∩ B)) := by
    rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul, Measure.restrict_apply₀ hm₁B,
      ← preimage_inter, inter_comm]
  have h2 : (ProbabilityTheory.cond μ₂ (f₂ ⁻¹' A)) (f₂ ⁻¹' B) =
      (μ₂ (f₂ ⁻¹' A))⁻¹ * μ₂ (f₂ ⁻¹' (A ∩ B)) := by
    rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul, Measure.restrict_apply₀ hm₂B,
      ← preimage_inter, inter_comm]
  rw [measureReal_def, measureReal_def, h1, h2, h.measure_mem_eq hA,
    h.measure_mem_eq (hA.inter hB)]

private lemma map_fst_eq_of_identDistrib_pair {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {X₁ Y₁ : Ω₁ → ℝ} {X₂ Y₂ : Ω₂ → ℝ}
    (h : IdentDistrib (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) μ₁ μ₂) :
    μ₁.map X₁ = μ₂.map X₂ :=
  (h.comp measurable_fst).map_eq

private lemma map_snd_eq_of_identDistrib_pair {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {X₁ Y₁ : Ω₁ → ℝ} {X₂ Y₂ : Ω₂ → ℝ}
    (h : IdentDistrib (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) μ₁ μ₂) :
    μ₁.map Y₁ = μ₂.map Y₂ :=
  (h.comp measurable_snd).map_eq

private lemma cond_real_pair_eq_of_identDistrib {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {X₁ Y₁ : Ω₁ → ℝ} {X₂ Y₂ : Ω₂ → ℝ}
    (h : IdentDistrib (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) μ₁ μ₂)
    (S T : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T) :
    (ProbabilityTheory.cond μ₁ (X₁ ⁻¹' S)).real (Y₁ ⁻¹' T) =
      (ProbabilityTheory.cond μ₂ (X₂ ⁻¹' S)).real (Y₂ ⁻¹' T) := by
  have hA : MeasurableSet (S ×ˢ (Set.univ : Set ℝ)) := hS.prod MeasurableSet.univ
  have hB : MeasurableSet ((Set.univ : Set ℝ) ×ˢ T) := MeasurableSet.univ.prod hT
  have hp := cond_real_preimage_eq_of_identDistrib h hA hB
  have hpreS₁ : (fun ω ↦ (X₁ ω, Y₁ ω)) ⁻¹' (S ×ˢ Set.univ) = X₁ ⁻¹' S := by ext ω; simp
  have hpreT₁ : (fun ω ↦ (X₁ ω, Y₁ ω)) ⁻¹' (Set.univ ×ˢ T) = Y₁ ⁻¹' T := by ext ω; simp
  have hpreS₂ : (fun ω ↦ (X₂ ω, Y₂ ω)) ⁻¹' (S ×ˢ Set.univ) = X₂ ⁻¹' S := by ext ω; simp
  have hpreT₂ : (fun ω ↦ (X₂ ω, Y₂ ω)) ⁻¹' (Set.univ ×ˢ T) = Y₂ ⁻¹' T := by ext ω; simp
  rwa [hpreS₁, hpreT₁, hpreS₂, hpreT₂] at hp

/-- Joint-law invariance of `condUpperTailQuotient` under `IdentDistrib` of `(X₁, Y₁)` and
`(X₂, Y₂)`. -/
theorem condUpperTailQuotient_eq_of_identDistrib {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {X₁ Y₁ : Ω₁ → ℝ} {X₂ Y₂ : Ω₂ → ℝ}
    (h : IdentDistrib (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) μ₁ μ₂) (t : ℝ) :
    condUpperTailQuotient μ₁ X₁ Y₁ t = condUpperTailQuotient μ₂ X₂ Y₂ t := by
  rw [condUpperTailQuotient_def, condUpperTailQuotient_def,
    map_fst_eq_of_identDistrib_pair h, map_snd_eq_of_identDistrib_pair h]
  exact cond_real_pair_eq_of_identDistrib h (Set.Ioi ((μ₂.map X₂).quantile t))
    (Set.Ioi ((μ₂.map Y₂).quantile t)) measurableSet_Ioi measurableSet_Ioi

/-- Joint-law invariance of `condLowerTailQuotient` under `IdentDistrib` of `(X₁, Y₁)` and
`(X₂, Y₂)`. -/
theorem condLowerTailQuotient_eq_of_identDistrib {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {X₁ Y₁ : Ω₁ → ℝ} {X₂ Y₂ : Ω₂ → ℝ}
    (h : IdentDistrib (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) μ₁ μ₂) (t : ℝ) :
    condLowerTailQuotient μ₁ X₁ Y₁ t = condLowerTailQuotient μ₂ X₂ Y₂ t := by
  rw [condLowerTailQuotient_def, condLowerTailQuotient_def,
    map_fst_eq_of_identDistrib_pair h, map_snd_eq_of_identDistrib_pair h]
  exact cond_real_pair_eq_of_identDistrib h (Set.Iic ((μ₂.map X₂).quantile t))
    (Set.Iic ((μ₂.map Y₂).quantile t)) measurableSet_Iic measurableSet_Iic

/-- Joint-law invariance of `HasCondUpperTailDep`. -/
theorem hasCondUpperTailDep_iff_of_identDistrib {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {X₁ Y₁ : Ω₁ → ℝ} {X₂ Y₂ : Ω₂ → ℝ}
    (h : IdentDistrib (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) μ₁ μ₂) {c : ℝ} :
    HasCondUpperTailDep μ₁ X₁ Y₁ c ↔ HasCondUpperTailDep μ₂ X₂ Y₂ c := by
  have hX_id : IdentDistrib X₁ X₂ μ₁ μ₂ := h.comp measurable_fst
  have hfun : condUpperTailQuotient μ₁ X₁ Y₁ = condUpperTailQuotient μ₂ X₂ Y₂ :=
    funext (condUpperTailQuotient_eq_of_identDistrib h)
  have hmeas (t : ℝ) :
      μ₁ {ω | (μ₁.map X₁).quantile t < X₁ ω} = μ₂ {ω | (μ₂.map X₂).quantile t < X₂ ω} := by
    rw [hX_id.map_eq]; exact hX_id.measure_mem_eq measurableSet_Ioi
  simp only [hasCondUpperTailDep_iff, hfun, hmeas]

/-- Joint-law invariance of `HasCondLowerTailDep`. -/
theorem hasCondLowerTailDep_iff_of_identDistrib {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {X₁ Y₁ : Ω₁ → ℝ} {X₂ Y₂ : Ω₂ → ℝ}
    (h : IdentDistrib (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) μ₁ μ₂) {c : ℝ} :
    HasCondLowerTailDep μ₁ X₁ Y₁ c ↔ HasCondLowerTailDep μ₂ X₂ Y₂ c := by
  have hX_id : IdentDistrib X₁ X₂ μ₁ μ₂ := h.comp measurable_fst
  have hfun : condLowerTailQuotient μ₁ X₁ Y₁ = condLowerTailQuotient μ₂ X₂ Y₂ :=
    funext (condLowerTailQuotient_eq_of_identDistrib h)
  have hmeas (t : ℝ) :
      μ₁ {ω | X₁ ω ≤ (μ₁.map X₁).quantile t} = μ₂ {ω | X₂ ω ≤ (μ₂.map X₂).quantile t} := by
    rw [hX_id.map_eq]; exact hX_id.measure_mem_eq measurableSet_Iic
  simp only [hasCondLowerTailDep_iff, hfun, hmeas]

/-! #### Exact Copula Representations for Continuous (Atomless) Marginals -/

section AtomlessMargins

/-- For an atomless marginal `μ.map X` and `t ∈ (0, 1)`, the upper quantile-exceedance conditioning
event `{ω | (μ.map X).quantile t < X ω}` has exact real probability `1 - t`. -/
theorem measureReal_quantile_lt_of_noAtoms {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) [NullSingletonClass (μ.map X)]
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    μ.real {ω | (μ.map X).quantile t < X ω} = 1 - t := by
  change μ.real (X ⁻¹' Set.Ioi ((μ.map X).quantile t)) = 1 - t
  rw [← map_measureReal_apply hX measurableSet_Ioi, Measure.measureReal_Ioi_eq_one_sub_cdf,
    Measure.cdf_quantile_of_noAtoms (μ.map X) ht.1 ht.2]

/-- For an atomless marginal `μ.map X` and `t ∈ (0, 1)`, the lower quantile-sublevel conditioning
event `{ω | X ω ≤ (μ.map X).quantile t}` has exact real probability `t`. -/
theorem measureReal_le_quantile_of_noAtoms {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) [NullSingletonClass (μ.map X)]
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    μ.real {ω | X ω ≤ (μ.map X).quantile t} = t := by
  change μ.real (X ⁻¹' Set.Iic ((μ.map X).quantile t)) = t
  rw [← map_measureReal_apply hX measurableSet_Iic, ← cdf_eq_real,
    Measure.cdf_quantile_of_noAtoms (μ.map X) ht.1 ht.2]

private lemma cond_real_apply_of_measurableSet {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {s t : Set Ω} (ht : MeasurableSet t) :
    (ProbabilityTheory.cond μ s).real t = μ.real (s ∩ t) / μ.real s := by
  rw [measureReal_def, ProbabilityTheory.cond_apply' ht, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, inv_mul_eq_div]

private lemma jointCdf_map_pair_at_quantiles {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)] {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    jointCdf (μ.map fun ω ↦ (X ω, Y ω)) ((μ.map X).quantile t) ((μ.map Y).quantile t) =
      sklarCopula (μ.map fun ω ↦ (X ω, Y ω)) ⟨t, ht.1.le, ht.2.le⟩ ⟨t, ht.1.le, ht.2.le⟩ := by
  let π := μ.map fun ω ↦ (X ω, Y ω)
  have hfst : π.fst = μ.map X := by
    rw [Measure.fst, Measure.map_map measurable_fst (hX.prodMk hY)]; rfl
  have hsnd : π.snd = μ.map Y := by
    rw [Measure.snd, Measure.map_map measurable_snd (hX.prodMk hY)]; rfl
  have hu₁ : cdfUnit π.fst ((μ.map X).quantile t) = ⟨t, ht.1.le, ht.2.le⟩ := by
    ext; rw [coe_cdfUnit, hfst, Measure.cdf_quantile_of_noAtoms (μ.map X) ht.1 ht.2]
  have hu₂ : cdfUnit π.snd ((μ.map Y).quantile t) = ⟨t, ht.1.le, ht.2.le⟩ := by
    ext; rw [coe_cdfUnit, hsnd, Measure.cdf_quantile_of_noAtoms (μ.map Y) ht.1 ht.2]
  rw [jointCdf_eq_sklarCopula π, hu₁, hu₂]

/-- **Conditional-quantile upper tail copula representation**: for continuous (atomless)
marginals and `t ∈ (0, 1)`,
`condUpperTailQuotient μ X Y t = 2 - (1 - C(t, t)) / (1 - t)`,
where `C = sklarCopula (μ.map fun ω ↦ (X ω, Y ω))`. -/
theorem condUpperTailQuotient_eq_two_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    condUpperTailQuotient μ X Y t =
      2 - (1 - sklarCopula (μ.map fun ω ↦ (X ω, Y ω))
        ⟨t, ht.1.le, ht.2.le⟩ ⟨t, ht.1.le, ht.2.le⟩) / (1 - t) := by
  let π := μ.map fun ω ↦ (X ω, Y ω)
  let qX := (μ.map X).quantile t
  let qY := (μ.map Y).quantile t
  have hfst : π.fst = μ.map X := by
    rw [Measure.fst, Measure.map_map measurable_fst (hX.prodMk hY)]; rfl
  have hsnd : π.snd = μ.map Y := by
    rw [Measure.snd, Measure.map_map measurable_snd (hX.prodMk hY)]; rfl
  have hinter : μ.real ({ω | qX < X ω} ∩ {ω | qY < Y ω}) = jointSurvival π qX qY := by
    have hpre : ({ω | qX < X ω} ∩ {ω | qY < Y ω}) =
        (fun ω ↦ (X ω, Y ω)) ⁻¹' (Set.Ioi qX ×ˢ Set.Ioi qY) := by ext ω; simp [qX, qY]
    rw [hpre, jointSurvival_def, ← map_measureReal_apply (hX.prodMk hY)
      (measurableSet_Ioi.prod measurableSet_Ioi)]
  have hsurv : jointSurvival π qX qY =
      1 - 2 * t + sklarCopula π ⟨t, ht.1.le, ht.2.le⟩ ⟨t, ht.1.le, ht.2.le⟩ := by
    rw [jointSurvival_eq π qX qY, hfst, hsnd,
      Measure.cdf_quantile_of_noAtoms (μ.map X) ht.1 ht.2,
      Measure.cdf_quantile_of_noAtoms (μ.map Y) ht.1 ht.2,
      jointCdf_map_pair_at_quantiles μ hX hY ht]; ring
  have h1mt : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
  rw [condUpperTailQuotient_def, cond_real_apply_of_measurableSet μ (measurableSet_lt
    measurable_const hY), measureReal_quantile_lt_of_noAtoms μ hX ht, hinter, hsurv]
  field_simp [h1mt]; ring

/-- For continuous (atomless) marginals and `t ∈ (0, 1)`, `condUpperTailQuotient μ X Y t` agrees
with `(sklarCopula (μ.map fun ω ↦ (X ω, Y ω))).upperTailQuotient t`. -/
theorem condUpperTailQuotient_eq_upperTailQuotient {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    condUpperTailQuotient μ X Y t =
      (sklarCopula (μ.map fun ω ↦ (X ω, Y ω))).upperTailQuotient t := by
  have h1mt : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
  rw [condUpperTailQuotient_eq_two_sub μ hX hY ht,
    (sklarCopula (μ.map fun ω ↦ (X ω, Y ω))).upperTailQuotient_of_mem_Ioo ht]
  field_simp [h1mt]; ring

/-- **Conditional-quantile lower tail copula representation**: for continuous (atomless)
marginals and `t ∈ (0, 1)`, `condLowerTailQuotient μ X Y t = C(t, t) / t`,
where `C = sklarCopula (μ.map fun ω ↦ (X ω, Y ω))`. -/
theorem condLowerTailQuotient_eq_div {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    condLowerTailQuotient μ X Y t =
      sklarCopula (μ.map fun ω ↦ (X ω, Y ω)) ⟨t, ht.1.le, ht.2.le⟩ ⟨t, ht.1.le, ht.2.le⟩ / t := by
  let qX := (μ.map X).quantile t
  let qY := (μ.map Y).quantile t
  have hinter : μ.real ({ω | X ω ≤ qX} ∩ {ω | Y ω ≤ qY}) =
      jointCdf (μ.map fun ω ↦ (X ω, Y ω)) qX qY := by
    have hpre : ({ω | X ω ≤ qX} ∩ {ω | Y ω ≤ qY}) =
        (fun ω ↦ (X ω, Y ω)) ⁻¹' (Set.Iic qX ×ˢ Set.Iic qY) := by ext ω; simp [qX, qY]
    rw [hpre, jointCdf_def, ← map_measureReal_apply (hX.prodMk hY)
      (measurableSet_Iic.prod measurableSet_Iic)]
  rw [condLowerTailQuotient_def, cond_real_apply_of_measurableSet μ (measurableSet_le hY
    measurable_const), measureReal_le_quantile_of_noAtoms μ hX ht, hinter,
    jointCdf_map_pair_at_quantiles μ hX hY ht]

/-- For continuous (atomless) marginals and `t ∈ (0, 1)`, `condLowerTailQuotient μ X Y t` agrees
with `(sklarCopula (μ.map fun ω ↦ (X ω, Y ω))).lowerTailQuotient t`. -/
theorem condLowerTailQuotient_eq_lowerTailQuotient {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    condLowerTailQuotient μ X Y t =
      (sklarCopula (μ.map fun ω ↦ (X ω, Y ω))).lowerTailQuotient t := by
  rw [condLowerTailQuotient_eq_div μ hX hY ht,
    (sklarCopula (μ.map fun ω ↦ (X ω, Y ω))).lowerTailQuotient_of_mem_Ioo ht]

/-- **Equivalence of Conditional-Quantile and Copula Upper Tail Dependence**: for continuous
(atomless) marginals, `(X, Y)` has conditional-quantile upper tail-dependence parameter `c` iff
its Sklar copula has upper tail-dependence coefficient `c`. -/
theorem hasCondUpperTailDep_iff_hasUpperTailDep_sklarCopula {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)] {c : ℝ} :
    HasCondUpperTailDep μ X Y c ↔
      (sklarCopula (μ.map fun ω ↦ (X ω, Y ω))).HasUpperTailDep c := by
  rw [hasCondUpperTailDep_iff, Copula.hasUpperTailDep_iff_nhdsLT]
  have hpos : ∀ᶠ t in 𝓝[<] (1 : ℝ), μ {ω | (μ.map X).quantile t < X ω} ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    rw [← measureReal_ne_zero_iff (measure_ne_top μ _),
      measureReal_quantile_lt_of_noAtoms μ hX ht]
    exact sub_ne_zero.mpr ht.2.ne'
  have hcongr : condUpperTailQuotient μ X Y =ᶠ[𝓝[<] (1 : ℝ)]
      (sklarCopula (μ.map fun ω ↦ (X ω, Y ω))).upperTailQuotient := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    exact condUpperTailQuotient_eq_upperTailQuotient μ hX hY ht
  exact ⟨fun ⟨_, hlim⟩ ↦ hlim.congr' hcongr, fun hlim ↦ ⟨hpos, hlim.congr' hcongr.symm⟩⟩

/-- **Equivalence of Conditional-Quantile and Copula Lower Tail Dependence**: for continuous
(atomless) marginals, `(X, Y)` has conditional-quantile lower tail-dependence parameter `c` iff
its Sklar copula has lower tail-dependence coefficient `c`. -/
theorem hasCondLowerTailDep_iff_hasLowerTailDep_sklarCopula {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)] {c : ℝ} :
    HasCondLowerTailDep μ X Y c ↔
      (sklarCopula (μ.map fun ω ↦ (X ω, Y ω))).HasLowerTailDep c := by
  rw [hasCondLowerTailDep_iff, Copula.hasLowerTailDep_iff_nhdsGT]
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), μ {ω | X ω ≤ (μ.map X).quantile t} ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [← measureReal_ne_zero_iff (measure_ne_top μ _),
      measureReal_le_quantile_of_noAtoms μ hX ht]
    exact ht.1.ne'
  have hcongr : condLowerTailQuotient μ X Y =ᶠ[𝓝[>] (0 : ℝ)]
      (sklarCopula (μ.map fun ω ↦ (X ω, Y ω))).lowerTailQuotient := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact condLowerTailQuotient_eq_lowerTailQuotient μ hX hY ht
  exact ⟨fun ⟨_, hlim⟩ ↦ hlim.congr' hcongr, fun hlim ↦ ⟨hpos, hlim.congr' hcongr.symm⟩⟩

end AtomlessMargins

end CondTailDependence

/-! ### 2. Auto-Tail-Dependence Function and Parameter -/

section AutoTailDependence

/-- Auto-tail-dependence function
`λ^t_{X_{i+h} | X_i} = ℙ(X_{i+h} > F_{X_i}⁻¹(t) | X_i > F_{X_i}⁻¹(t))` of `X : ℕ → Ω → ℝ`. -/
def autoTailDepFun {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ) (i h : ℕ)
    (t : ℝ) : ℝ :=
  (ProbabilityTheory.cond μ {ω | (μ.map (X i)).quantile t < X i ω}).real
    {ω | (μ.map (X i)).quantile t < X (i + h) ω}

/-- Definitional unfolding of `autoTailDepFun`. -/
theorem autoTailDepFun_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (i h : ℕ) (t : ℝ) : autoTailDepFun μ X i h t =
      (ProbabilityTheory.cond μ {ω | (μ.map (X i)).quantile t < X i ω}).real
        {ω | (μ.map (X i)).quantile t < X (i + h) ω} := (rfl)

/-- Predicate asserting that `X` has auto-tail-dependence parameter `c` at index `i` and lag `h`,
with positive conditioning-event mass eventually as `t → 1⁻`. -/
def HasAutoTailDep {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ) (i h : ℕ)
    (c : ℝ) : Prop :=
  (∀ᶠ t in 𝓝[<] (1 : ℝ), μ {ω | (μ.map (X i)).quantile t < X i ω} ≠ 0) ∧
    Tendsto (autoTailDepFun μ X i h) (𝓝[<] 1) (𝓝 c)

/-- Definitional unfolding of `HasAutoTailDep`. -/
theorem hasAutoTailDep_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (i h : ℕ) (c : ℝ) : HasAutoTailDep μ X i h c =
      ((∀ᶠ t in 𝓝[<] (1 : ℝ), μ {ω | (μ.map (X i)).quantile t < X i ω} ≠ 0) ∧
        Tendsto (autoTailDepFun μ X i h) (𝓝[<] 1) (𝓝 c)) := (rfl)

@[simp, grind =]
theorem hasAutoTailDep_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {i h : ℕ} {c : ℝ} : HasAutoTailDep μ X i h c ↔
      (∀ᶠ t in 𝓝[<] (1 : ℝ), μ {ω | (μ.map (X i)).quantile t < X i ω} ≠ 0) ∧
        Tendsto (autoTailDepFun μ X i h) (𝓝[<] 1) (𝓝 c) := Iff.rfl

/-- Uniqueness of the auto-tail-dependence parameter when it exists. -/
theorem HasAutoTailDep.unique {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {i h : ℕ} {c₁ c₂ : ℝ} (h₁ : HasAutoTailDep μ X i h c₁) (h₂ : HasAutoTailDep μ X i h c₂) :
    c₁ = c₂ := tendsto_nhds_unique h₁.2 h₂.2

/-- Every auto-tail-dependence value `autoTailDepFun μ X i h t` lies in `[0, 1]`. -/
theorem autoTailDepFun_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (i h : ℕ) (t : ℝ) : autoTailDepFun μ X i h t ∈ Set.Icc (0 : ℝ) 1 :=
  cond_real_mem_Icc μ _ _

/-- Every auto-tail-dependence parameter lies in `[0, 1]`. -/
theorem HasAutoTailDep.mem_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {i h : ℕ} {c : ℝ} (hc : HasAutoTailDep μ X i h c) : c ∈ Set.Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto hc.2 (Eventually.of_forall (autoTailDepFun_mem_Icc μ X i h))

/-- When `X (i + h)` and `X i` have the same marginal distribution under `μ`,
`autoTailDepFun μ X i h` coincides with `condUpperTailQuotient μ (X i) (X (i + h))`. -/
theorem autoTailDepFun_eq_condUpperTailQuotient {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {i h : ℕ} (hid : IdentDistrib (X (i + h)) (X i) μ μ) (t : ℝ) :
    autoTailDepFun μ X i h t = condUpperTailQuotient μ (X i) (X (i + h)) t := by
  rw [autoTailDepFun_def, condUpperTailQuotient_def, hid.map_eq]

/-- Under identical marginal laws `IdentDistrib (X (i + h)) (X i) μ μ`, `HasAutoTailDep μ X i h c`
is equivalent to `HasCondUpperTailDep μ (X i) (X (i + h)) c`. -/
theorem hasAutoTailDep_iff_hasCondUpperTailDep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {i h : ℕ} (hid : IdentDistrib (X (i + h)) (X i) μ μ) {c : ℝ} :
    HasAutoTailDep μ X i h c ↔ HasCondUpperTailDep μ (X i) (X (i + h)) c := by
  have hfun : autoTailDepFun μ X i h = condUpperTailQuotient μ (X i) (X (i + h)) :=
    funext (autoTailDepFun_eq_condUpperTailQuotient hid)
  rw [hasAutoTailDep_iff, hasCondUpperTailDep_iff, hfun]

/-- **Shift invariance of `autoTailDepFun` for stationary lagged pairs**: if `(X_i, X_{i+h})` has
the same joint distribution as `(X_1, X_{1+h})` under `μ`, then
`autoTailDepFun μ X i h t = autoTailDepFun μ X 1 h t`. -/
theorem autoTailDepFun_eq_of_identDistrib_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {i h : ℕ}
    (hpair : IdentDistrib (fun ω ↦ (X i ω, X (i + h) ω)) (fun ω ↦ (X 1 ω, X (1 + h) ω)) μ μ)
    (t : ℝ) : autoTailDepFun μ X i h t = autoTailDepFun μ X 1 h t := by
  rw [autoTailDepFun_def, autoTailDepFun_def, map_fst_eq_of_identDistrib_pair hpair]
  exact cond_real_pair_eq_of_identDistrib hpair (Set.Ioi ((μ.map (X 1)).quantile t))
    (Set.Ioi ((μ.map (X 1)).quantile t)) measurableSet_Ioi measurableSet_Ioi

/-- **Shift invariance of `HasAutoTailDep` for stationary lagged pairs**: if `(X_i, X_{i+h})` has
the same joint distribution as `(X_1, X_{1+h})`, then
`HasAutoTailDep μ X i h c ↔ HasAutoTailDep μ X 1 h c`. -/
theorem hasAutoTailDep_iff_of_identDistrib_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {i h : ℕ}
    (hpair : IdentDistrib (fun ω ↦ (X i ω, X (i + h) ω)) (fun ω ↦ (X 1 ω, X (1 + h) ω)) μ μ)
    {c : ℝ} : HasAutoTailDep μ X i h c ↔ HasAutoTailDep μ X 1 h c := by
  have hXi : IdentDistrib (X i) (X 1) μ μ := hpair.comp measurable_fst
  have hfun : autoTailDepFun μ X i h = autoTailDepFun μ X 1 h :=
    funext (autoTailDepFun_eq_of_identDistrib_pair hpair)
  have hmeas (t : ℝ) :
      μ {ω | (μ.map (X i)).quantile t < X i ω} = μ {ω | (μ.map (X 1)).quantile t < X 1 ω} := by
    rw [hXi.map_eq]; exact hXi.measure_mem_eq measurableSet_Ioi
  simp only [hasAutoTailDep_iff, hfun, hmeas]

private lemma identDistrib_lagged_pair_of_iid {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hid : ∀ k, IdentDistrib (X k) (X 1) μ μ)
    (hindep : Pairwise fun j k ↦ IndepFun (X j) (X k) μ) (i h : ℕ) :
    IdentDistrib (fun ω ↦ (X i ω, X (i + h) ω)) (fun ω ↦ (X 1 ω, X (1 + h) ω)) μ μ := by
  rcases eq_or_ne h 0 with rfl | hh
  · exact (hid i).comp (u := fun a : ℝ ↦ (a, a)) (measurable_id.prodMk measurable_id)
  · exact IdentDistrib.prodMk (hid i) ((hid (i + h)).trans (hid (1 + h)).symm)
      (hindep (by omega)) (hindep (by omega))

/-- **Shift invariance of `autoTailDepFun` for i.i.d. sequences**: for pairwise independent
identically distributed random variables `X_k`,
`autoTailDepFun μ X i h t = autoTailDepFun μ X 1 h t` for all indices `i, h : ℕ` (including
finite-sample indices `1 ≤ i` and `i ≤ n - h`). -/
theorem autoTailDepFun_eq_of_iid {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hid : ∀ k, IdentDistrib (X k) (X 1) μ μ)
    (hindep : Pairwise fun j k ↦ IndepFun (X j) (X k) μ) (i h : ℕ) (t : ℝ) :
    autoTailDepFun μ X i h t = autoTailDepFun μ X 1 h t := by
  refine autoTailDepFun_eq_of_identDistrib_pair ?_ t
  rcases eq_or_ne h 0 with rfl | hh
  · exact ⟨(hX i).aemeasurable.prodMk (hX i).aemeasurable,
      (hX 1).aemeasurable.prodMk (hX 1).aemeasurable,
      ((hid i).comp (u := fun a : ℝ ↦ (a, a)) (measurable_id.prodMk measurable_id)).map_eq⟩
  · exact IdentDistrib.prodMk (hid i) ((hid (i + h)).trans (hid (1 + h)).symm)
      (hindep (by omega)) (hindep (by omega))

/-- For an i.i.d. sequence with atomless common marginal `μ.map (X 1)` and positive lag `0 < h`,
the auto-tail-dependence parameter equals `0`. -/
theorem hasAutoTailDep_zero_of_iid {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hid : ∀ k, IdentDistrib (X k) (X 1) μ μ)
    (hindep : Pairwise fun j k ↦ IndepFun (X j) (X k) μ)
    [NullSingletonClass (μ.map (X 1))] {i h : ℕ} (hh : 0 < h) :
    HasAutoTailDep μ X i h 0 := by
  rw [hasAutoTailDep_iff_of_identDistrib_pair (identDistrib_lagged_pair_of_iid hid hindep i h),
    hasAutoTailDep_iff_hasCondUpperTailDep (hid (1 + h))]
  let _ : NullSingletonClass (μ.map (X (1 + h))) := by rw [(hid (1 + h)).map_eq]; infer_instance
  rw [hasCondUpperTailDep_iff_hasUpperTailDep_sklarCopula μ (hX 1) (hX (1 + h))]
  have hprod : μ.map (fun ω ↦ (X 1 ω, X (1 + h) ω)) = (μ.map (X 1)).prod (μ.map (X (1 + h))) :=
    (hindep (by omega)).map_prod_eq_prod_map_map (hX 1).aemeasurable (hX (1 + h)).aemeasurable
  have hcop : sklarCopula (μ.map fun ω ↦ (X 1 ω, X (1 + h) ω)) = Copula.indep := by
    refine (eq_sklarCopula_of_jointCdf_eq (μ.map fun ω ↦ (X 1 ω, X (1 + h) ω)) fun x y ↦ ?_).symm
    have hfst : (μ.map fun ω ↦ (X 1 ω, X (1 + h) ω)).fst = μ.map (X 1) := by
      rw [hprod, Measure.fst_prod]
    have hsnd : (μ.map fun ω ↦ (X 1 ω, X (1 + h) ω)).snd = μ.map (X (1 + h)) := by
      rw [hprod, Measure.snd_prod]
    rw [hprod, jointCdf_prod, Copula.indep_apply, coe_cdfUnit, coe_cdfUnit]
    simp only [← hprod, hfst, hsnd]
  rw [hcop]; exact Copula.hasUpperTailDep_indep

end AutoTailDependence

end Papers.arxiv_2502_01271
