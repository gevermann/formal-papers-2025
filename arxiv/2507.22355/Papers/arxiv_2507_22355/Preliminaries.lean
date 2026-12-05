module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia, Jinyan Pan, "Markov Decision
   Processes with Value-at-Risk Criterion", arXiv:2507.22355, https://arxiv.org/abs/2507.22355.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.TotalVariationAmbiguity
public import TauCeti.Probability.Quantile
import TauCeti.Probability.Quantile.Finite

/-!
# Preliminaries: Value-at-Risk, Left Predecessor, and Probability–VaR Duality

This module formalizes Section 2.1 of Li Xia and Jinyan Pan, *"Markov Decision Processes with
Value-at-Risk Criterion"* (`arXiv:2507.22355`): the lower Value-at-Risk `rvVaR` of a real
random variable at confidence level $\alpha \in (0, 1]$, its bridges to
`MeasureTheory.Measure.quantile` and `ProbabilityTheory.finVaR`, monotonicity and Galois
characterizations, the left predecessor `leftPred` in a finite support set, and the duality lemmas
for VaR maximization and minimization.

## Main declarations

- `Papers.«arxiv-2507.22355».rvVaR`, `Papers.«arxiv-2507.22355».rvVaR_eq_quantile_map`,
  `Papers.«arxiv-2507.22355».finVaR_eq_rvVaR'`, `Papers.«arxiv-2507.22355».rvVaR_mono_alpha`,
  `Papers.«arxiv-2507.22355».le_prob_rvVaR`, `Papers.«arxiv-2507.22355».rvVaR_le_iff`,
  `Papers.«arxiv-2507.22355».rvVaR_mem_of_ae_mem_finset`: Value-at-Risk, quantile and finite-state
  bridges, monotonicity in $\alpha$, right-continuity attainment, Galois characterization, and
  finite-support membership.
- `Papers.«arxiv-2507.22355».leftPred`, `Papers.«arxiv-2507.22355».leftPred_lt`,
  `Papers.«arxiv-2507.22355».le_leftPred_iff`,
  `Papers.«arxiv-2507.22355».prob_le_leftPred_eq_prob_lt`: left predecessor in a finite set of
  reals and tail-probability equivalence.
- `Papers.«arxiv-2507.22355».varMax_duality_lt`, `Papers.«arxiv-2507.22355».varMax_duality_ge`,
  `Papers.«arxiv-2507.22355».varMin_duality_ge`, `Papers.«arxiv-2507.22355».varMin_duality_lt`:
  duality relations for VaR maximization and minimization, together with `ProbabilityTheory.finVaR`
  specializations.

## Source correspondence

* `VaR_MDP_v11.tex` (Section 2.1, lines 339–536):
  - Eq. `\label{eq_var-def}`: `rvVaR`, `rvVaR_def`, `rvVaR_mono_alpha`, `le_prob_rvVaR`,
    `rvVaR_le_iff`.
  - Lemma `\label{lem_VaRmax}` (Eqs. `\label{eq_VaRmax-impr}`, `\label{eq_VaRmax-optim}`):
    `varMax_duality_lt`, `varMax_duality_ge`.
  - Eq. `\label{equ:pred}`: `leftPred`, `leftPred_def`, `prob_le_leftPred_eq_prob_lt`.
  - Lemma `\label{lem_VaRmin}` (Eqs. `\label{eq_VaRmin-impr}`, `\label{eq_VaRmin-optim}`):
    `varMin_duality_ge`, `varMin_duality_lt`.
  - Eqs. `\label{equ:new_svar}` and `\label{equ:new_tvar}`: `rvVaR_mem_of_ae_mem_finset`,
    `rvVaR_eq_sInf_mem_of_ae_mem_finset`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2507_22355

section RandomVariableVaR

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Lower Value-at-Risk of a real-valued random variable `X` under measure `P` at confidence
level `α`, defined as the infimum of thresholds `η` with `α ≤ P.real {ω | X ω ≤ η}`. -/
noncomputable def rvVaR (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) : ℝ :=
  sInf {η : ℝ | α ≤ P.real {ω | X ω ≤ η}}

/-- Unfolding formula for `rvVaR`. -/
lemma rvVaR_def (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    rvVaR P α X = sInf {η : ℝ | α ≤ P.real {ω | X ω ≤ η}} := rfl

private lemma cdf_map_eq_probReal (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (η : ℝ) :
    cdf (P.map X) η = P.real {ω | X ω ≤ η} := by
  rw [Measure.cdf_map P X hX.aemeasurable η]
  rfl

/-- Bridge equating `rvVaR P α X` with `(P.map X).quantile α` for a measurable random variable `X`
on a probability space. -/
theorem rvVaR_eq_quantile_map (P : Measure Ω) [IsProbabilityMeasure P] (α : ℝ)
    {X : Ω → ℝ} (hX : Measurable X) :
    rvVaR P α X = (P.map X).quantile α := by
  rw [rvVaR_def, Measure.quantile_def]
  congr 1; ext η
  simp only [Set.mem_ofPred_eq, cdf_map_eq_probReal P hX]

/-- On a probability space, for any positive level `α > 0`, the upper-level tail set
`{η : ℝ | α ≤ P.real {ω | X ω ≤ η}}` is bounded below. -/
theorem bddBelow_setOf_le_prob (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {α : ℝ} (hα : 0 < α) :
    BddBelow {η : ℝ | α ≤ P.real {ω | X ω ≤ η}} := by
  have heq : {η : ℝ | α ≤ P.real {ω | X ω ≤ η}} = {η : ℝ | α ≤ cdf (P.map X) η} := by
    ext η
    simp only [Set.mem_ofPred_eq, cdf_map_eq_probReal P hX]
  rw [heq]
  exact Measure.bddBelow_setOf_le_cdf (P.map X) hα

/-- On a probability space, for `α < 1`, `{η : ℝ | α ≤ P.real {ω | X ω ≤ η}}` is nonempty. -/
theorem nonempty_setOf_le_prob_of_lt_one (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {α : ℝ} (hα : α < 1) :
    {η : ℝ | α ≤ P.real {ω | X ω ≤ η}}.Nonempty := by
  obtain ⟨η, hη⟩ := Measure.nonempty_setOf_le_cdf (P.map X) hα
  refine ⟨η, ?_⟩
  rw [Set.mem_ofPred_eq, ← cdf_map_eq_probReal P hX]
  exact hη

/-- On a probability space, if `X` almost surely takes values in a finite set `Ysup`, then for
every `α ≤ 1` the set `{η : ℝ | α ≤ P.real {ω | X ω ≤ η}}` is nonempty. -/
theorem nonempty_setOf_le_prob_of_ae_mem_finset (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} {Ysup : Finset ℝ} (hY : ∀ᵐ ω ∂P, X ω ∈ (Ysup : Set ℝ))
    {α : ℝ} (hα : α ≤ 1) :
    {η : ℝ | α ≤ P.real {ω | X ω ≤ η}}.Nonempty := by
  obtain ⟨ω₀, hω₀⟩ := hY.exists
  let M : ℝ := Ysup.max' ⟨X ω₀, hω₀⟩
  refine ⟨M, ?_⟩
  have hae : ({ω | X ω ≤ M} : Set Ω) =ᵐ[P] Set.univ :=
    Filter.eventuallyEqSet_univ.mpr (hY.mono fun ω hω ↦ Ysup.le_max' (X ω) hω)
  rw [Set.mem_ofPred_eq, measureReal_congr hae, probReal_univ]
  exact hα

/-- Monotonicity of `rvVaR P α X` in the confidence level `α`, provided `0 < α₁` and the upper
tail set at `α₂` is nonempty. -/
theorem rvVaR_mono_alpha (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂)
    (hne : {η : ℝ | α₂ ≤ P.real {ω | X ω ≤ η}}.Nonempty) :
    rvVaR P α₁ X ≤ rvVaR P α₂ X :=
  csInf_le_csInf (bddBelow_setOf_le_prob P hX hα₁) hne fun _ hη ↦ hα.trans hη

/-- Monotonicity of `rvVaR P α X` on `(0, 1)`. -/
theorem rvVaR_mono_alpha_of_lt_one (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂)
    (hα₂ : α₂ < 1) :
    rvVaR P α₁ X ≤ rvVaR P α₂ X :=
  rvVaR_mono_alpha P hX hα₁ hα (nonempty_setOf_le_prob_of_lt_one P hX hα₂)

/-- Monotonicity of `rvVaR P α X` on `(0, 1]` when `X` almost surely takes values in a finite
set. -/
theorem rvVaR_mono_alpha_of_finite_range (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {Ysup : Finset ℝ}
    (hY : ∀ᵐ ω ∂P, X ω ∈ (Ysup : Set ℝ)) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂)
    (hα₂ : α₂ ≤ 1) :
    rvVaR P α₁ X ≤ rvVaR P α₂ X :=
  rvVaR_mono_alpha P hX hα₁ hα (nonempty_setOf_le_prob_of_ae_mem_finset P hY hα₂)

/-- Right-continuity attainment of `rvVaR`: for `α ∈ (0, 1]` with nonempty upper-level tail set,
the cumulative probability at `rvVaR P α X` is at least `α`. -/
theorem le_prob_rvVaR (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hne : {η : ℝ | α ≤ P.real {ω | X ω ≤ η}}.Nonempty) :
    α ≤ P.real {ω | X ω ≤ rvVaR P α X} := by
  rcases hα.2.lt_or_eq with hlt1 | rfl
  · rw [rvVaR_eq_quantile_map P α hX, ← cdf_map_eq_probReal P hX]
    exact Measure.le_cdf_quantile (P.map X) hlt1
  · have h_all : ∀ n : ℕ, ∀ᵐ ω ∂P, X ω ≤ rvVaR P 1 X + 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hlt : rvVaR P 1 X < rvVaR P 1 X + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right _ hpos
      obtain ⟨cₙ, hcₙ, hcₙ_lt⟩ := exists_lt_of_csInf_lt hne hlt
      have hreal : P.real {ω | X ω ≤ cₙ} = 1 := le_antisymm measureReal_le_one hcₙ
      have hmeas : MeasurableSet {ω | X ω ≤ cₙ} := hX measurableSet_Iic
      have hmeas_one : P {ω | X ω ≤ cₙ} = 1 := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def, hreal,
          ENNReal.ofReal_one]
      have hcompl : P {ω | X ω ≤ cₙ}ᶜ = 0 := (prob_compl_eq_zero_iff hmeas).mpr hmeas_one
      have hae_c : ∀ᵐ ω ∂P, X ω ≤ cₙ := by
        rw [ae_iff]
        exact hcompl
      exact hae_c.mono fun ω hω ↦ hω.trans hcₙ_lt.le
    have htend :
        Tendsto (fun n : ℕ ↦ rvVaR P 1 X + 1 / ((n : ℝ) + 1)) atTop (𝓝 (rvVaR P 1 X)) := by
      simpa using (tendsto_const_nhds (x := rvVaR P 1 X)).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hae : ∀ᵐ ω ∂P, X ω ≤ rvVaR P 1 X :=
      (ae_all_iff.mpr h_all).mono fun ω hω ↦ ge_of_tendsto htend (Eventually.of_forall hω)
    have hset : ({ω | X ω ≤ rvVaR P 1 X} : Set Ω) =ᵐ[P] Set.univ :=
      Filter.eventuallyEqSet_univ.mpr hae
    rw [measureReal_congr hset, probReal_univ]

/-- Specialization of `le_prob_rvVaR` to `α ∈ (0, 1)`. -/
theorem le_prob_rvVaR_of_mem_Ioo (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    α ≤ P.real {ω | X ω ≤ rvVaR P α X} :=
  le_prob_rvVaR P hX ⟨hα.1, hα.2.le⟩ (nonempty_setOf_le_prob_of_lt_one P hX hα.2)

/-- Specialization of `le_prob_rvVaR` for `α ∈ (0, 1]` when `X` almost surely takes values in a
finite set. -/
theorem le_prob_rvVaR_of_ae_mem_finset (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {Ysup : Finset ℝ}
    (hY : ∀ᵐ ω ∂P, X ω ∈ (Ysup : Set ℝ)) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    α ≤ P.real {ω | X ω ≤ rvVaR P α X} :=
  le_prob_rvVaR P hX hα (nonempty_setOf_le_prob_of_ae_mem_finset P hY hα.2)

/-- Galois characterization of `rvVaR`: for `α ∈ (0, 1]` with nonempty upper-level tail set,
`rvVaR P α X ≤ η ↔ α ≤ P.real {ω | X ω ≤ η}`. -/
theorem rvVaR_le_iff (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hne : {η : ℝ | α ≤ P.real {ω | X ω ≤ η}}.Nonempty) (η : ℝ) :
    rvVaR P α X ≤ η ↔ α ≤ P.real {ω | X ω ≤ η} := by
  refine ⟨fun hle ↦ ?_, fun hprob ↦ csInf_le (bddBelow_setOf_le_prob P hX hα.1) hprob⟩
  exact (le_prob_rvVaR P hX hα hne).trans (measureReal_mono fun ω hω ↦ hω.trans hle)

/-- Strict Galois characterization of `rvVaR`: `η < rvVaR P α X ↔ P.real {ω | X ω ≤ η} < α`. -/
theorem lt_rvVaR_iff (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hne : {η : ℝ | α ≤ P.real {ω | X ω ≤ η}}.Nonempty) (η : ℝ) :
    η < rvVaR P α X ↔ P.real {ω | X ω ≤ η} < α := by
  rw [← not_le, rvVaR_le_iff P hX hα hne η, not_le]

/-- Galois characterization of `rvVaR` for `α ∈ (0, 1)`. -/
theorem rvVaR_le_iff_of_mem_Ioo (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (η : ℝ) :
    rvVaR P α X ≤ η ↔ α ≤ P.real {ω | X ω ≤ η} :=
  rvVaR_le_iff P hX ⟨hα.1, hα.2.le⟩ (nonempty_setOf_le_prob_of_lt_one P hX hα.2) η

/-- Strict Galois characterization of `rvVaR` for `α ∈ (0, 1)`. -/
theorem lt_rvVaR_iff_of_mem_Ioo (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (η : ℝ) :
    η < rvVaR P α X ↔ P.real {ω | X ω ≤ η} < α :=
  lt_rvVaR_iff P hX ⟨hα.1, hα.2.le⟩ (nonempty_setOf_le_prob_of_lt_one P hX hα.2) η

/-- Galois characterization of `rvVaR` for `α ∈ (0, 1]` when `X` almost surely takes values in a
finite set `Ysup`. -/
theorem rvVaR_le_iff_of_finite_range (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {Ysup : Finset ℝ}
    (hY : ∀ᵐ ω ∂P, X ω ∈ (Ysup : Set ℝ)) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (η : ℝ) :
    rvVaR P α X ≤ η ↔ α ≤ P.real {ω | X ω ≤ η} :=
  rvVaR_le_iff P hX hα (nonempty_setOf_le_prob_of_ae_mem_finset P hY hα.2) η

/-- Strict Galois characterization of `rvVaR` for `α ∈ (0, 1]` when `X` almost surely takes
values in a finite set `Ysup`. -/
theorem lt_rvVaR_iff_of_finite_range (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {Ysup : Finset ℝ}
    (hY : ∀ᵐ ω ∂P, X ω ∈ (Ysup : Set ℝ)) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (η : ℝ) :
    η < rvVaR P α X ↔ P.real {ω | X ω ≤ η} < α :=
  lt_rvVaR_iff P hX hα (nonempty_setOf_le_prob_of_ae_mem_finset P hY hα.2) η

/-- For `α ∈ (0, 1]`, if `Y` almost surely takes values in a finite set `Ysup`, then
`rvVaR P α Y ∈ Ysup`. -/
theorem rvVaR_mem_of_ae_mem_finset (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) {Ysup : Finset ℝ}
    (hYsup : ∀ᵐ ω ∂P, Y ω ∈ (Ysup : Set ℝ)) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    rvVaR P α Y ∈ Ysup := by
  classical
  let q := rvVaR P α Y
  let t := Ysup.filter (· ≤ q)
  have ht : t.Nonempty := by
    by_contra hempty
    have hae : ({ω | Y ω ≤ q} : Set Ω) =ᵐ[P] (∅ : Set Ω) := by
      refine Filter.eventuallyEqSet_empty.mpr (hYsup.mono fun ω hω hle ↦ ?_)
      exact hempty ⟨Y ω, Finset.mem_filter.mpr ⟨hω, hle⟩⟩
    have hzero : P.real {ω | Y ω ≤ q} = 0 := by rw [measureReal_congr hae, measureReal_empty]
    have hle := le_prob_rvVaR_of_ae_mem_finset P hY hYsup hα
    rw [show rvVaR P α Y = q from rfl, hzero] at hle
    exact hα.1.not_ge hle
  let a := t.max' ht
  have ha_mem : a ∈ t := t.max'_mem ht
  have ha_le : a ≤ q := (Finset.mem_filter.mp ha_mem).2
  have ha_eq : ({ω | Y ω ≤ a} : Set Ω) =ᵐ[P] {ω | Y ω ≤ q} := by
    filter_upwards [hYsup] with ω hω
    exact ⟨fun h ↦ h.trans ha_le, fun h ↦ t.le_max' (Y ω) (Finset.mem_filter.mpr ⟨hω, h⟩)⟩
  have hprob_a : α ≤ P.real {ω | Y ω ≤ a} := by
    rw [measureReal_congr ha_eq]
    exact le_prob_rvVaR_of_ae_mem_finset P hY hYsup hα
  have hq_le : q ≤ a := (rvVaR_le_iff_of_finite_range P hY hYsup hα a).mpr hprob_a
  have hqa : q = a := le_antisymm hq_le ha_le
  rw [show rvVaR P α Y = q from rfl, hqa]
  exact (Finset.mem_filter.mp ha_mem).1

/-- For `α ∈ (0, 1]` and `Y` almost surely in `Ysup`, `rvVaR P α Y` is the least element of
`{η ∈ (Ysup : Set ℝ) | α ≤ P.real {ω | Y ω ≤ η}}`. -/
theorem isLeast_rvVaR_of_ae_mem_finset (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) {Ysup : Finset ℝ}
    (hYsup : ∀ᵐ ω ∂P, Y ω ∈ (Ysup : Set ℝ)) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    IsLeast {η : ℝ | η ∈ (Ysup : Set ℝ) ∧ α ≤ P.real {ω | Y ω ≤ η}} (rvVaR P α Y) :=
  ⟨⟨rvVaR_mem_of_ae_mem_finset P hY hYsup hα, le_prob_rvVaR_of_ae_mem_finset P hY hYsup hα⟩,
    fun _ hη ↦ (rvVaR_le_iff_of_finite_range P hY hYsup hα _).mpr hη.2⟩

/-- Simplification of `rvVaR` over a finite support set `Ysup` for `α ∈ (0, 1]`. -/
theorem rvVaR_eq_sInf_mem_of_ae_mem_finset (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) {Ysup : Finset ℝ}
    (hYsup : ∀ᵐ ω ∂P, Y ω ∈ (Ysup : Set ℝ)) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    rvVaR P α Y = sInf {η : ℝ | η ∈ (Ysup : Set ℝ) ∧ α ≤ P.real {ω | Y ω ≤ η}} :=
  (isLeast_rvVaR_of_ae_mem_finset P hY hYsup hα).csInf_eq.symm

/-- Finite-minimum representation of `rvVaR` over a finite support set `Ysup` for `α ∈ (0, 1]`. -/
theorem rvVaR_eq_min'_of_ae_mem_finset (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) {Ysup : Finset ℝ}
    (hYsup : ∀ᵐ ω ∂P, Y ω ∈ (Ysup : Set ℝ)) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    [DecidablePred fun η ↦ α ≤ P.real {ω | Y ω ≤ η}] :
    rvVaR P α Y = (Ysup.filter fun η ↦ α ≤ P.real {ω | Y ω ≤ η}).min'
      ⟨rvVaR P α Y, Finset.mem_filter.mpr
        ⟨rvVaR_mem_of_ae_mem_finset P hY hYsup hα,
          le_prob_rvVaR_of_ae_mem_finset P hY hYsup hα⟩⟩ := by
  have hleast := isLeast_rvVaR_of_ae_mem_finset P hY hYsup hα
  have hmin := (Ysup.filter fun η ↦ α ≤ P.real {ω | Y ω ≤ η}).isLeast_min'
    ⟨rvVaR P α Y, Finset.mem_filter.mpr
      ⟨rvVaR_mem_of_ae_mem_finset P hY hYsup hα, le_prob_rvVaR_of_ae_mem_finset P hY hYsup hα⟩⟩
  have hset : ((Ysup.filter fun η ↦ α ≤ P.real {ω | Y ω ≤ η} : Finset ℝ) : Set ℝ) =
      {η : ℝ | η ∈ (Ysup : Set ℝ) ∧ α ≤ P.real {ω | Y ω ≤ η}} := by
    ext η; rw [Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq, Finset.mem_coe]
  rw [hset] at hmin
  exact hleast.unique hmin

end RandomVariableVaR

section LeftPredecessor

/-- Left predecessor of `η` in a finite set `Y : Finset ℝ`: the largest element of `Y` strictly
less than `η` if one exists, and `η - 1` otherwise. -/
noncomputable def leftPred (Y : Finset ℝ) (η : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if h : (Y.filter (· < η)).Nonempty then (Y.filter (· < η)).max' h else η - 1

/-- Unfolding formula for `leftPred`. -/
lemma leftPred_def (Y : Finset ℝ) (η : ℝ) [DecidablePred (· < η)] :
    leftPred Y η =
      if h : (Y.filter (· < η)).Nonempty then (Y.filter (· < η)).max' h else η - 1 := by
  have hsub : Classical.decPred (· < η) = ‹DecidablePred (· < η)› := Subsingleton.elim _ _
  dsimp only [leftPred]
  congr!

/-- `leftPred Y η` is always strictly less than `η`. -/
theorem leftPred_lt (Y : Finset ℝ) (η : ℝ) : leftPred Y η < η := by
  classical
  rw [leftPred_def]
  split_ifs with h
  · exact (Finset.mem_filter.mp ((Y.filter (· < η)).max'_mem h)).2
  · linarith

/-- When `Y` is nonempty and `Y.min' hY < η`, `leftPred Y η` equals the maximum element of
`Y.filter (· < η)`. -/
lemma leftPred_eq_max'_of_min'_lt (Y : Finset ℝ) (η : ℝ) [DecidablePred (· < η)]
    (hY : Y.Nonempty) (hmin : Y.min' hY < η) :
    leftPred Y η = (Y.filter (· < η)).max'
      ⟨Y.min' hY, Finset.mem_filter.mpr ⟨Y.min'_mem hY, hmin⟩⟩ := by
  rw [leftPred_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨Y.min' hY, Finset.mem_filter.mpr ⟨Y.min'_mem hY, hmin⟩⟩)

/-- When `Y` is nonempty and `η ≤ Y.min' hY`, `leftPred Y η = η - 1`. -/
lemma leftPred_eq_sub_one_of_le_min' (Y : Finset ℝ) (η : ℝ)
    (hY : Y.Nonempty) (hle : η ≤ Y.min' hY) :
    leftPred Y η = η - 1 := by
  classical
  rw [leftPred_def]
  split_ifs with h
  · obtain ⟨y, hy⟩ := h
    obtain ⟨hyY, hylt⟩ := Finset.mem_filter.mp hy
    exact False.elim ((hle.trans (Y.min'_le y hyY)).not_gt hylt)
  · rfl

/-- When every element of `Y` is at least `η`, `leftPred Y η = η - 1`. -/
lemma leftPred_eq_sub_one_of_forall_le (Y : Finset ℝ) (η : ℝ) (hle : ∀ y ∈ Y, η ≤ y) :
    leftPred Y η = η - 1 := by
  classical
  rw [leftPred_def]
  split_ifs with h
  · obtain ⟨y, hy⟩ := h
    obtain ⟨hyY, hylt⟩ := Finset.mem_filter.mp hy
    exact False.elim ((hle y hyY).not_gt hylt)
  · rfl

/-- When `Y.min' hY < η`, `leftPred Y η` belongs to `Y`. -/
lemma mem_leftPred_of_min'_lt (Y : Finset ℝ) (η : ℝ)
    (hY : Y.Nonempty) (hmin : Y.min' hY < η) :
    leftPred Y η ∈ Y := by
  classical
  rw [leftPred_eq_max'_of_min'_lt Y η hY hmin]
  exact Finset.filter_subset _ Y (Finset.max'_mem _ _)

/-- For `y ∈ Y`, `y ≤ leftPred Y η` if and only if `y < η`. -/
theorem le_leftPred_iff {Y : Finset ℝ} {η y : ℝ} (hy : y ∈ Y) :
    y ≤ leftPred Y η ↔ y < η := by
  classical
  refine ⟨fun hle ↦ hle.trans_lt (leftPred_lt Y η), fun hlt ↦ ?_⟩
  rw [leftPred_def]
  split_ifs with h
  · exact Finset.le_max' _ y (Finset.mem_filter.mpr ⟨hy, hlt⟩)
  · exact False.elim (h ⟨y, Finset.mem_filter.mpr ⟨hy, hlt⟩⟩)

/-- For `y ∈ Y`, `leftPred Y η < y` if and only if `η ≤ y`. -/
theorem leftPred_lt_iff_of_mem {Y : Finset ℝ} {η y : ℝ} (hy : y ∈ Y) :
    leftPred Y η < y ↔ η ≤ y := by
  rw [← not_le, le_leftPred_iff hy, not_lt]

/-- If `X` almost surely takes values in `Y`, then `P.real {ω | X ω ≤ leftPred Y η}` equals
`P.real {ω | X ω < η}`. -/
theorem prob_le_leftPred_eq_prob_lt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {X : Ω → ℝ} {Y : Finset ℝ} (hY : ∀ᵐ ω ∂P, X ω ∈ (Y : Set ℝ))
    (η : ℝ) :
    P.real {ω | X ω ≤ leftPred Y η} = P.real {ω | X ω < η} := by
  refine measureReal_congr ?_
  filter_upwards [hY] with ω hω
  exact le_leftPred_iff hω

end LeftPredecessor

section DualityLemmas

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- Duality relation for VaR maximization (strict improvement direction):
`P₂.real {ω | Y ω ≤ rvVaR P₁ α X} < α ↔ rvVaR P₁ α X < rvVaR P₂ α Y`. -/
theorem varMax_duality_lt (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (X : Ω₁ → ℝ) {Y : Ω₂ → ℝ} (hY : Measurable Y) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hY_ne : {η : ℝ | α ≤ P₂.real {ω | Y ω ≤ η}}.Nonempty) :
    P₂.real {ω | Y ω ≤ rvVaR P₁ α X} < α ↔ rvVaR P₁ α X < rvVaR P₂ α Y :=
  (lt_rvVaR_iff P₂ hY hα hY_ne (rvVaR P₁ α X)).symm

/-- Duality relation for VaR maximization (optimality / non-improvement direction):
`α ≤ P₂.real {ω | Y ω ≤ rvVaR P₁ α X} ↔ rvVaR P₂ α Y ≤ rvVaR P₁ α X`. -/
theorem varMax_duality_ge (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (X : Ω₁ → ℝ) {Y : Ω₂ → ℝ} (hY : Measurable Y) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hY_ne : {η : ℝ | α ≤ P₂.real {ω | Y ω ≤ η}}.Nonempty) :
    α ≤ P₂.real {ω | Y ω ≤ rvVaR P₁ α X} ↔ rvVaR P₂ α Y ≤ rvVaR P₁ α X :=
  (rvVaR_le_iff P₂ hY hα hY_ne (rvVaR P₁ α X)).symm

/-- VaR maximization duality (strict improvement) for `α ∈ (0, 1)`. -/
theorem varMax_duality_lt_of_mem_Ioo (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
    [IsProbabilityMeasure P₂] (X : Ω₁ → ℝ) {Y : Ω₂ → ℝ} (hY : Measurable Y)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    P₂.real {ω | Y ω ≤ rvVaR P₁ α X} < α ↔ rvVaR P₁ α X < rvVaR P₂ α Y :=
  varMax_duality_lt P₁ P₂ X hY ⟨hα.1, hα.2.le⟩ (nonempty_setOf_le_prob_of_lt_one P₂ hY hα.2)

/-- VaR maximization duality (optimality) for `α ∈ (0, 1)`. -/
theorem varMax_duality_ge_of_mem_Ioo (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
    [IsProbabilityMeasure P₂] (X : Ω₁ → ℝ) {Y : Ω₂ → ℝ} (hY : Measurable Y)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    α ≤ P₂.real {ω | Y ω ≤ rvVaR P₁ α X} ↔ rvVaR P₂ α Y ≤ rvVaR P₁ α X :=
  varMax_duality_ge P₁ P₂ X hY ⟨hα.1, hα.2.le⟩ (nonempty_setOf_le_prob_of_lt_one P₂ hY hα.2)

/-- VaR maximization duality (strict improvement) for `α ∈ (0, 1]` when `Y` almost surely takes
values in a finite set. -/
theorem varMax_duality_lt_of_finite_range (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
    [IsProbabilityMeasure P₂] (X : Ω₁ → ℝ) {Y : Ω₂ → ℝ} (hY : Measurable Y)
    {Ysup : Finset ℝ} (hYsup : ∀ᵐ ω ∂P₂, Y ω ∈ (Ysup : Set ℝ))
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    P₂.real {ω | Y ω ≤ rvVaR P₁ α X} < α ↔ rvVaR P₁ α X < rvVaR P₂ α Y :=
  varMax_duality_lt P₁ P₂ X hY hα (nonempty_setOf_le_prob_of_ae_mem_finset P₂ hYsup hα.2)

/-- VaR maximization duality (optimality) for `α ∈ (0, 1]` when `Y` almost surely takes values in a
finite set. -/
theorem varMax_duality_ge_of_finite_range (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
    [IsProbabilityMeasure P₂] (X : Ω₁ → ℝ) {Y : Ω₂ → ℝ} (hY : Measurable Y)
    {Ysup : Finset ℝ} (hYsup : ∀ᵐ ω ∂P₂, Y ω ∈ (Ysup : Set ℝ))
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    α ≤ P₂.real {ω | Y ω ≤ rvVaR P₁ α X} ↔ rvVaR P₂ α Y ≤ rvVaR P₁ α X :=
  varMax_duality_ge P₁ P₂ X hY hα (nonempty_setOf_le_prob_of_ae_mem_finset P₂ hYsup hα.2)

/-- Duality relation for VaR minimization (strict improvement direction): for `Y` almost surely in a
finite set `Ysup` and `α ∈ (0, 1]`,
`α ≤ P₂.real {ω | Y ω ≤ leftPred Ysup (rvVaR P₁ α X)} ↔ rvVaR P₂ α Y < rvVaR P₁ α X`. -/
theorem varMin_duality_ge (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (X : Ω₁ → ℝ) {Y : Ω₂ → ℝ} (hY : Measurable Y) {Ysup : Finset ℝ}
    (hYsup : ∀ᵐ ω ∂P₂, Y ω ∈ (Ysup : Set ℝ)) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    α ≤ P₂.real {ω | Y ω ≤ leftPred Ysup (rvVaR P₁ α X)} ↔ rvVaR P₂ α Y < rvVaR P₁ α X := by
  refine ⟨fun hprob ↦ ?_, fun hlt ↦ ?_⟩
  · have hle : rvVaR P₂ α Y ≤ leftPred Ysup (rvVaR P₁ α X) :=
      (rvVaR_le_iff_of_finite_range P₂ hY hYsup hα _).mpr hprob
    exact hle.trans_lt (leftPred_lt Ysup (rvVaR P₁ α X))
  · have hmem : rvVaR P₂ α Y ∈ Ysup := rvVaR_mem_of_ae_mem_finset P₂ hY hYsup hα
    have hle : rvVaR P₂ α Y ≤ leftPred Ysup (rvVaR P₁ α X) :=
      (le_leftPred_iff hmem).mpr hlt
    exact (rvVaR_le_iff_of_finite_range P₂ hY hYsup hα _).mp hle

/-- Duality relation for VaR minimization (optimality / non-improvement direction): for `Y` almost
surely in a finite set `Ysup` and `α ∈ (0, 1]`,
`P₂.real {ω | Y ω ≤ leftPred Ysup (rvVaR P₁ α X)} < α ↔ rvVaR P₁ α X ≤ rvVaR P₂ α Y`. -/
theorem varMin_duality_lt (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (X : Ω₁ → ℝ) {Y : Ω₂ → ℝ} (hY : Measurable Y) {Ysup : Finset ℝ}
    (hYsup : ∀ᵐ ω ∂P₂, Y ω ∈ (Ysup : Set ℝ)) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    P₂.real {ω | Y ω ≤ leftPred Ysup (rvVaR P₁ α X)} < α ↔ rvVaR P₁ α X ≤ rvVaR P₂ α Y := by
  rw [← not_le, varMin_duality_ge P₁ P₂ X hY hYsup hα, not_lt]

end DualityLemmas

section FiniteDistributionVaR

/-- Bridge equating `finCdf q Z η` with the real probability measure under `hq.toPMF.toMeasure`
of `{ω | Z ω ≤ η}`. -/
theorem finCdf_eq_probReal {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {q : Ω → ℝ} (hq : IsProbDist q) (Z : Ω → ℝ) (η : ℝ) :
    finCdf q Z η = hq.toPMF.toMeasure.real {ω | Z ω ≤ η} := by
  let _ : IsProbabilityMeasure hq.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hq.toPMF
  rw [finCdf_eq_cdf_map hq Z η,
    Measure.cdf_map _ Z (measurable_of_finite Z).aemeasurable η]
  rfl

/-- Bridge equating discrete finite-state `finVaR q α Z` with `rvVaR hq.toPMF.toMeasure α Z`. -/
theorem finVaR_eq_rvVaR' {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {q : Ω → ℝ} (hq : IsProbDist q) (α : ℝ) (Z : Ω → ℝ) :
    finVaR q α Z = rvVaR hq.toPMF.toMeasure α Z := by
  rw [finVaR_def, rvVaR_def]
  congr 1; ext η
  simp only [Set.mem_ofPred_eq, finCdf_eq_probReal hq Z]

/-- Galois characterization for finite-state `finVaR`: for `α ∈ (0, 1]`,
`finVaR q α Z ≤ η ↔ α ≤ finCdf q Z η`. -/
theorem finVaR_le_iff {Ω : Type*} [Fintype Ω] {q : Ω → ℝ} (hq : IsProbDist q)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (Z : Ω → ℝ) (η : ℝ) :
    finVaR q α Z ≤ η ↔ α ≤ finCdf q Z η := by
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  let _ : IsProbabilityMeasure hq.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hq.toPMF
  have hae : ∀ᵐ ω ∂hq.toPMF.toMeasure, Z ω ∈ ((Finset.univ.image Z : Finset ℝ) : Set ℝ) :=
    ae_of_all _ fun ω ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem Z (Finset.mem_univ ω))
  rw [finVaR_eq_rvVaR' hq α Z, finCdf_eq_probReal hq Z η]
  exact rvVaR_le_iff_of_finite_range hq.toPMF.toMeasure (measurable_of_finite Z) hae hα η

/-- Strict Galois characterization for finite-state `finVaR`: for `α ∈ (0, 1]`,
`η < finVaR q α Z ↔ finCdf q Z η < α`. -/
theorem lt_finVaR_iff {Ω : Type*} [Fintype Ω] {q : Ω → ℝ} (hq : IsProbDist q)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (Z : Ω → ℝ) (η : ℝ) :
    η < finVaR q α Z ↔ finCdf q Z η < α := by
  rw [← not_le, finVaR_le_iff hq hα Z η, not_le]

/-- Monotonicity of `finVaR q α Z` in `α` on `(0, 1]`. -/
theorem finVaR_mono_alpha {Ω : Type*} [Fintype Ω] {q : Ω → ℝ} (hq : IsProbDist q)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) (hα₂ : α₂ ≤ 1) (Z : Ω → ℝ) :
    finVaR q α₁ Z ≤ finVaR q α₂ Z :=
  (finVaR_le_iff hq ⟨hα₁, hα.trans hα₂⟩ Z _).mpr
    (hα.trans (le_finCdf_finVaR hq ⟨hα₁.trans_le hα, hα₂⟩ Z))

/-- For `α ∈ (0, 1]`, `finVaR q α Z` belongs to `Finset.univ.image Z`. -/
theorem finVaR_mem_image {Ω : Type*} [Fintype Ω] {q : Ω → ℝ} (hq : IsProbDist q)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (Z : Ω → ℝ) :
    finVaR q α Z ∈ Finset.univ.image Z := by
  obtain ⟨ω₀, _, hZ₀⟩ := exists_pos_eq_finVaR hq hα Z
  exact hZ₀ ▸ Finset.mem_image_of_mem Z (Finset.mem_univ ω₀)

/-- If `Z` takes values in `Λ : Finset ℝ`, then `finVaR q α Z ∈ Λ` for `α ∈ (0, 1]`. -/
theorem finVaR_mem_of_forall_mem {Ω : Type*} [Fintype Ω] {q : Ω → ℝ} (hq : IsProbDist q)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) {Z : Ω → ℝ} {Λ : Finset ℝ}
    (hΛ : ∀ ω, Z ω ∈ Λ) :
    finVaR q α Z ∈ Λ := by
  obtain ⟨ω₀, _, hZ₀⟩ := exists_pos_eq_finVaR hq hα Z
  exact hZ₀ ▸ hΛ ω₀

/-- Least-element characterization of `finVaR` inside any finite carrier `Λ` containing the range
of `Z`. -/
theorem isLeast_finVaR_of_forall_mem {Ω : Type*} [Fintype Ω] {q : Ω → ℝ} (hq : IsProbDist q)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) {Z : Ω → ℝ} {Λ : Finset ℝ}
    (hΛ : ∀ ω, Z ω ∈ Λ) :
    IsLeast {η : ℝ | η ∈ (Λ : Set ℝ) ∧ α ≤ finCdf q Z η} (finVaR q α Z) :=
  ⟨⟨finVaR_mem_of_forall_mem hq hα hΛ, le_finCdf_finVaR hq hα Z⟩,
    fun _ hη ↦ (finVaR_le_iff hq hα Z _).mpr hη.2⟩

/-- Simplification of `finVaR` to `sInf` over a finite set `Λ` containing the range of `Z`. -/
theorem finVaR_eq_sInf_mem {Ω : Type*} [Fintype Ω] {q : Ω → ℝ} (hq : IsProbDist q)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) {Z : Ω → ℝ} {Λ : Finset ℝ}
    (hΛ : ∀ ω, Z ω ∈ Λ) :
    finVaR q α Z = sInf {η : ℝ | η ∈ (Λ : Set ℝ) ∧ α ≤ finCdf q Z η} :=
  (isLeast_finVaR_of_forall_mem hq hα hΛ).csInf_eq.symm

/-- Simplification of `finVaR` to `Finset.min'` over a finite set `Λ` containing the range of
`Z`. -/
theorem finVaR_eq_min'_mem {Ω : Type*} [Fintype Ω] {q : Ω → ℝ} (hq : IsProbDist q)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) {Z : Ω → ℝ} {Λ : Finset ℝ}
    (hΛ : ∀ ω, Z ω ∈ Λ) [DecidablePred fun η ↦ α ≤ finCdf q Z η] :
    finVaR q α Z = (Λ.filter fun η ↦ α ≤ finCdf q Z η).min'
      ⟨finVaR q α Z, Finset.mem_filter.mpr
        ⟨finVaR_mem_of_forall_mem hq hα hΛ, le_finCdf_finVaR hq hα Z⟩⟩ := by
  have hleast := isLeast_finVaR_of_forall_mem hq hα hΛ
  have hmin := (Λ.filter fun η ↦ α ≤ finCdf q Z η).isLeast_min'
    ⟨finVaR q α Z, Finset.mem_filter.mpr
      ⟨finVaR_mem_of_forall_mem hq hα hΛ, le_finCdf_finVaR hq hα Z⟩⟩
  have hset : ((Λ.filter fun η ↦ α ≤ finCdf q Z η : Finset ℝ) : Set ℝ) =
      {η : ℝ | η ∈ (Λ : Set ℝ) ∧ α ≤ finCdf q Z η} := by
    ext η; rw [Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq, Finset.mem_coe]
  rw [hset] at hmin
  exact hleast.unique hmin

/-- Simplification of `finVaR` to `sInf` over `Finset.univ.image Z`. -/
theorem finVaR_eq_sInf_image {Ω : Type*} [Fintype Ω] {q : Ω → ℝ} (hq : IsProbDist q)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (Z : Ω → ℝ) :
    finVaR q α Z =
      sInf {η : ℝ | η ∈ (Finset.univ.image Z : Set ℝ) ∧ α ≤ finCdf q Z η} :=
  finVaR_eq_sInf_mem hq hα fun ω ↦ Finset.mem_image_of_mem Z (Finset.mem_univ ω)

/-- Finite-state VaR maximization duality (strict improvement):
`finCdf q₂ Z₂ (finVaR q₁ α Z₁) < α ↔ finVaR q₁ α Z₁ < finVaR q₂ α Z₂`. -/
theorem finVaR_max_duality_lt {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    {q₁ : Ω₁ → ℝ} {q₂ : Ω₂ → ℝ} (hq₂ : IsProbDist q₂)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (Z₁ : Ω₁ → ℝ) (Z₂ : Ω₂ → ℝ) :
    finCdf q₂ Z₂ (finVaR q₁ α Z₁) < α ↔ finVaR q₁ α Z₁ < finVaR q₂ α Z₂ :=
  (lt_finVaR_iff hq₂ hα Z₂ (finVaR q₁ α Z₁)).symm

/-- Finite-state VaR maximization duality (optimality):
`α ≤ finCdf q₂ Z₂ (finVaR q₁ α Z₁) ↔ finVaR q₂ α Z₂ ≤ finVaR q₁ α Z₁`. -/
theorem finVaR_max_duality_ge {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    {q₁ : Ω₁ → ℝ} {q₂ : Ω₂ → ℝ} (hq₂ : IsProbDist q₂)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (Z₁ : Ω₁ → ℝ) (Z₂ : Ω₂ → ℝ) :
    α ≤ finCdf q₂ Z₂ (finVaR q₁ α Z₁) ↔ finVaR q₂ α Z₂ ≤ finVaR q₁ α Z₁ :=
  (finVaR_le_iff hq₂ hα Z₂ (finVaR q₁ α Z₁)).symm

/-- Discrete tail probability at the left predecessor equals the strict lower-tail mass
`∑ ω, {ω | Z ω < η}.indicator q ω` whenever `Z` takes values in `Ysup`. -/
theorem finCdf_leftPred_eq {Ω : Type*} [Fintype Ω] (q : Ω → ℝ) (Z : Ω → ℝ)
    {Ysup : Finset ℝ} (hY : ∀ ω, Z ω ∈ Ysup) (η : ℝ) :
    finCdf q Z (leftPred Ysup η) = ∑ ω : Ω, {ω | Z ω < η}.indicator q ω := by
  rw [finCdf_apply]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hiff : Z ω ≤ leftPred Ysup η ↔ Z ω < η := le_leftPred_iff (hY ω)
  by_cases h : Z ω < η
  · simp [h, hiff.mpr h]
  · have hn : ¬ Z ω ≤ leftPred Ysup η := fun hle ↦ h (hiff.mp hle)
    simp [h, hn]

/-- Finite-state VaR minimization duality (strict improvement):
`α ≤ finCdf q₂ Z₂ (leftPred Ysup (finVaR q₁ α Z₁)) ↔ finVaR q₂ α Z₂ < finVaR q₁ α Z₁`. -/
theorem finVaR_min_duality_ge {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    {q₁ : Ω₁ → ℝ} {q₂ : Ω₂ → ℝ} (hq₂ : IsProbDist q₂)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (Z₁ : Ω₁ → ℝ) (Z₂ : Ω₂ → ℝ)
    {Ysup : Finset ℝ} (hY : ∀ ω, Z₂ ω ∈ Ysup) :
    α ≤ finCdf q₂ Z₂ (leftPred Ysup (finVaR q₁ α Z₁)) ↔ finVaR q₂ α Z₂ < finVaR q₁ α Z₁ := by
  refine ⟨fun hprob ↦ ?_, fun hlt ↦ ?_⟩
  · exact ((finVaR_le_iff hq₂ hα Z₂ _).mpr hprob).trans_lt (leftPred_lt Ysup _)
  · have hmem : finVaR q₂ α Z₂ ∈ Ysup := finVaR_mem_of_forall_mem hq₂ hα hY
    exact (finVaR_le_iff hq₂ hα Z₂ _).mp ((le_leftPred_iff hmem).mpr hlt)

/-- Finite-state VaR minimization duality (optimality):
`finCdf q₂ Z₂ (leftPred Ysup (finVaR q₁ α Z₁)) < α ↔ finVaR q₁ α Z₁ ≤ finVaR q₂ α Z₂`. -/
theorem finVaR_min_duality_lt {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    {q₁ : Ω₁ → ℝ} {q₂ : Ω₂ → ℝ} (hq₂ : IsProbDist q₂)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (Z₁ : Ω₁ → ℝ) (Z₂ : Ω₂ → ℝ)
    {Ysup : Finset ℝ} (hY : ∀ ω, Z₂ ω ∈ Ysup) :
    finCdf q₂ Z₂ (leftPred Ysup (finVaR q₁ α Z₁)) < α ↔ finVaR q₁ α Z₁ ≤ finVaR q₂ α Z₂ := by
  rw [← not_le, finVaR_min_duality_ge hq₂ hα Z₁ Z₂ hY, not_lt]

/-- Specialization of `finVaR_min_duality_ge` with `Ysup = Finset.univ.image Z₂`. -/
theorem finVaR_min_duality_ge_image {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    {q₁ : Ω₁ → ℝ} {q₂ : Ω₂ → ℝ} (hq₂ : IsProbDist q₂)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (Z₁ : Ω₁ → ℝ) (Z₂ : Ω₂ → ℝ) :
    α ≤ finCdf q₂ Z₂ (leftPred (Finset.univ.image Z₂) (finVaR q₁ α Z₁)) ↔
      finVaR q₂ α Z₂ < finVaR q₁ α Z₁ :=
  finVaR_min_duality_ge hq₂ hα Z₁ Z₂ fun ω ↦ Finset.mem_image_of_mem Z₂ (Finset.mem_univ ω)

/-- Specialization of `finVaR_min_duality_lt` with `Ysup = Finset.univ.image Z₂`. -/
theorem finVaR_min_duality_lt_image {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    {q₁ : Ω₁ → ℝ} {q₂ : Ω₂ → ℝ} (hq₂ : IsProbDist q₂)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (Z₁ : Ω₁ → ℝ) (Z₂ : Ω₂ → ℝ) :
    finCdf q₂ Z₂ (leftPred (Finset.univ.image Z₂) (finVaR q₁ α Z₁)) < α ↔
      finVaR q₁ α Z₁ ≤ finVaR q₂ α Z₂ :=
  finVaR_min_duality_lt hq₂ hα Z₁ Z₂ fun ω ↦ Finset.mem_image_of_mem Z₂ (Finset.mem_univ ω)

end FiniteDistributionVaR

end Papers.arxiv_2507_22355
